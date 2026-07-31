import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #49: [1/18, 4/35, 55/2, 3/25, 7/11, 2/7]

Vector representation:
```
-1 -2  0  0  0
 2  0 -1 -1  0
-1  0  1  0  1
 0  1 -2  0  0
 0  0  0  1 -1
 1  0  0 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family of "top" states
`(0, B, 0, D, 0)` (registers `a`, `c`, `e` empty). Restricting attention to the
`d`-only sub-family `(0, 0, 0, D, 0)` gives a Collatz-like, mod-4 dependent index
map (`D ≈ 7D/4`, with irregular carries). Widening to the full family
`(0, B, 0, D, 0)` — i.e. keeping the small carry register `B` — turns this into a
clean map. Writing `r = B mod 2` and `M = D - ⌊B/2⌋` (the `d`-value left after the
`R6,R1` `b`-drain), every top advances to another top by

* `M` even: `(B, D) ↦ (r + M/2, 2M - 1)`;
* `M` odd:  `(B, D) ↦ (r + (M-9)/2, 2M - 2)`.

The quantity `2D - B` grows by a factor `≈ 7/4` on every macro-step and the
invariant `B + 18 ≤ 2D` is preserved, so the machine never reaches a halting
state and runs forever.

## Proof structure

Each canonical macro-step `(0,B,0,D,0) ⊢⁺ (0,B',0,D',0)` decomposes into phases,
captured by the reusable lemmas below:

* **`bdrain`** (`R6,R1` repeated): drains `B` by two and `D` by one per round,
  leaving `(0, r, 0, M, 0)` with `r ∈ {0,1}`.
* **`buildFull0`/`buildFull1`** (`R6`, then `R3,R2` growth chain): moves all of `d`
  into `a` while growing `e`, reaching `(M, r, 0, 0, M-1)`.
* **`drainA0`/`drainA1`** (`R3` repeated): moves `a` into `c` and `e`, reaching
  `(0, r, M, 0, 2M-1)`.
* **`drainC`** (`R4` repeated): halves `c` into `b`.
* **`drainE`** (`R5` repeated) and **`oddtail`** (`R5,R2,R1,R1`): finish by moving
  `e` into `d`, forming the next top.

`regen0`/`regen1` assemble these into the canonical advance for each parity,
`advance` dispatches on the parity of `B`, and `progress_nonhalt` turns the
covered transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 171747
-/

namespace Sz23_694_unofficial_49

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+2, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- `b`-drain (`R6,R1` repeated): each round removes one `d` and two `b`. -/
theorem bdrain : ∀ k b d, (⟨0, b + 2 * k, 0, d + k, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  intro k; induction k with
  | zero => intro b d; rw [show b + 2 * 0 = b from by ring, show d + 0 = d from by ring]; finish
  | succ k ih =>
    intro b d
    rw [show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring,
      show d + (k + 1) = (d + k) + 1 from by ring]
    step fm; step fm
    exact ih b d

/-- Build round (`R3,R2`) with `b = 0`: one `d` becomes one `a` and one `e`. -/
theorem buildRound0 : ∀ j a e, (⟨a + 2, 0, 0, j, e⟩ : Q) [fm]⊢* ⟨a + 2 + j, 0, 0, 0, e + j⟩ := by
  intro j; induction j with
  | zero => intro a e; rw [show a + 2 + 0 = a + 2 from by ring, show e + 0 = e from by ring]; finish
  | succ j ih =>
    intro a e
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (e + 1))
    rw [show a + 1 + 2 + j = a + 2 + (j + 1) from by ring,
      show e + 1 + j = e + (j + 1) from by ring]; finish

/-- Build round (`R3,R2`) with `b = 1`. -/
theorem buildRound1 : ∀ j a e, (⟨a + 2, 1, 0, j, e⟩ : Q) [fm]⊢* ⟨a + 2 + j, 1, 0, 0, e + j⟩ := by
  intro j; induction j with
  | zero => intro a e; rw [show a + 2 + 0 = a + 2 from by ring, show e + 0 = e from by ring]; finish
  | succ j ih =>
    intro a e
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (e + 1))
    rw [show a + 1 + 2 + j = a + 2 + (j + 1) from by ring,
      show e + 1 + j = e + (j + 1) from by ring]; finish

/-- Full build (`R6` then `R3,R2` chain) with `b = 0`: `(0,0,0,m+1,0) ⊢⁺ (m+1,0,0,0,m)`. -/
theorem buildFull0 : ∀ m, (⟨0, 0, 0, m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨m + 1, 0, 0, 0, m⟩ := by
  intro m
  step fm
  rcases m with _ | m
  · finish
  · step fm; step fm
    apply stepStar_trans (buildRound0 m 0 1)
    rw [show 0 + 2 + m = m + 1 + 1 from by ring, show 1 + m = m + 1 from by ring]; finish

/-- Full build (`R6` then `R3,R2` chain) with `b = 1`. -/
theorem buildFull1 : ∀ m, (⟨0, 1, 0, m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨m + 1, 1, 0, 0, m⟩ := by
  intro m
  step fm
  rcases m with _ | m
  · finish
  · step fm; step fm
    apply stepStar_trans (buildRound1 m 0 1)
    rw [show 0 + 2 + m = m + 1 + 1 from by ring, show 1 + m = m + 1 from by ring]; finish

/-- `a`-drain (`R3` repeated) with `b = 0`: all of `a` moves into `c` and `e`. -/
theorem drainA0 : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + a, 0, e + a⟩ := by
  intro a; induction a with
  | zero => intro c e; rw [show c + 0 = c from by ring, show e + 0 = e from by ring]; finish
  | succ a ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show c + 1 + a = c + (a + 1) from by ring, show e + 1 + a = e + (a + 1) from by ring]; finish

/-- `a`-drain (`R3` repeated) with `b = 1`. -/
theorem drainA1 : ∀ a c e, (⟨a, 1, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 1, c + a, 0, e + a⟩ := by
  intro a; induction a with
  | zero => intro c e; rw [show c + 0 = c from by ring, show e + 0 = e from by ring]; finish
  | succ a ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show c + 1 + a = c + (a + 1) from by ring, show e + 1 + a = e + (a + 1) from by ring]; finish

/-- `c`-drain (`R4` repeated): every two units of `c` move one unit into `b`. -/
theorem drainC : ∀ n b c e, (⟨0, b, c + 2 * n, 0, e⟩ : Q) [fm]⊢* ⟨0, b + n, c, 0, e⟩ := by
  intro n; induction n with
  | zero => intro b c e; rw [show c + 2 * 0 = c from by ring, show b + 0 = b from by ring]; finish
  | succ n ih =>
    intro b c e
    rw [show c + 2 * (n + 1) = (c + 2 * n) + 2 from by ring]
    step fm
    apply stepStar_trans (ih (b + 1) c e)
    rw [show b + 1 + n = b + (n + 1) from by ring]; finish

/-- `e`-drain (`R5` repeated): all of `e` moves into `d`. -/
theorem drainE : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d + e, 0⟩ := by
  intro e; induction e with
  | zero => intro b d; rw [show d + 0 = d from by ring]; finish
  | succ e ih =>
    intro b d
    step fm
    apply stepStar_trans (ih b (d + 1))
    rw [show d + 1 + e = d + (e + 1) from by ring]; finish

/-- Odd-`M` tail (`R5,R2,R1,R1` then `e`-drain): resolves the `c = 1` leftover,
spending four units of `b`, then moves `e` into `d`. -/
theorem oddtail : ∀ b F, (⟨0, b + 4, 1, 0, F + 1⟩ : Q) [fm]⊢⁺ ⟨0, b, 0, F, 0⟩ := by
  intro b F
  step fm; step fm; step fm; step fm
  apply stepStar_trans (drainE F b 0)
  rw [show 0 + F = F from by ring]; finish

/-- Canonical advance from a `b = 0` seed `(0,0,0,M,0)` with `M ≥ 9`. -/
theorem regen0 : ∀ M, 9 ≤ M → ∃ B' D', B' + 18 ≤ 2 * D' ∧
    (⟨0, 0, 0, M, 0⟩ : Q) [fm]⊢⁺ ⟨0, B', 0, D', 0⟩ := by
  intro M hM
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have up : (⟨0, 0, 0, m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, m + 1, 0, 2 * m + 1⟩ := by
    apply stepPlus_stepStar_stepPlus (buildFull0 m)
    have h := drainA0 (m + 1) 0 m
    rw [show 0 + (m + 1) = m + 1 from by ring, show m + (m + 1) = 2 * m + 1 from by ring] at h
    exact h
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- m = t + t, so M = m + 1 is odd; use oddtail
    refine ⟨t - 4, 2 * m, by omega, ?_⟩
    apply stepPlus_stepStar_stepPlus up
    have hc := drainC t 0 1 (2 * m + 1)
    rw [show 1 + 2 * t = m + 1 from by omega, show 0 + t = t from by ring] at hc
    apply stepStar_trans hc
    have ht' := oddtail (t - 4) (2 * m)
    rw [show t - 4 + 4 = t from by omega] at ht'
    exact stepPlus_stepStar ht'
  · -- m = 2t + 1, so M = m + 1 is even; use drainE
    refine ⟨t + 1, 2 * m + 1, by omega, ?_⟩
    apply stepPlus_stepStar_stepPlus up
    have hc := drainC (t + 1) 0 0 (2 * m + 1)
    rw [show 0 + 2 * (t + 1) = m + 1 from by omega, show 0 + (t + 1) = t + 1 from by ring] at hc
    apply stepStar_trans hc
    have he := drainE (2 * m + 1) (t + 1) 0
    rw [show 0 + (2 * m + 1) = 2 * m + 1 from by ring] at he
    exact he

/-- Canonical advance from a `b = 1` seed `(0,1,0,M,0)` with `M ≥ 9`. -/
theorem regen1 : ∀ M, 9 ≤ M → ∃ B' D', B' + 18 ≤ 2 * D' ∧
    (⟨0, 1, 0, M, 0⟩ : Q) [fm]⊢⁺ ⟨0, B', 0, D', 0⟩ := by
  intro M hM
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have up : (⟨0, 1, 0, m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, m + 1, 0, 2 * m + 1⟩ := by
    apply stepPlus_stepStar_stepPlus (buildFull1 m)
    have h := drainA1 (m + 1) 0 m
    rw [show 0 + (m + 1) = m + 1 from by ring, show m + (m + 1) = 2 * m + 1 from by ring] at h
    exact h
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- m = t + t, so M = m + 1 is odd; use oddtail
    refine ⟨t - 3, 2 * m, by omega, ?_⟩
    apply stepPlus_stepStar_stepPlus up
    have hc := drainC t 1 1 (2 * m + 1)
    rw [show 1 + 2 * t = m + 1 from by omega, show 1 + t = t + 1 from by ring] at hc
    apply stepStar_trans hc
    have ht' := oddtail (t - 3) (2 * m)
    rw [show t - 3 + 4 = t + 1 from by omega] at ht'
    exact stepPlus_stepStar ht'
  · -- m = 2t + 1, so M = m + 1 is even; use drainE
    refine ⟨t + 2, 2 * m + 1, by omega, ?_⟩
    apply stepPlus_stepStar_stepPlus up
    have hc := drainC (t + 1) 1 0 (2 * m + 1)
    rw [show 0 + 2 * (t + 1) = m + 1 from by omega, show 1 + (t + 1) = t + 2 from by ring] at hc
    apply stepStar_trans hc
    have he := drainE (2 * m + 1) (t + 2) 0
    rw [show 0 + (2 * m + 1) = 2 * m + 1 from by ring] at he
    exact he

/-- Every canonical top `(0,B,0,D,0)` with `B + 18 ≤ 2D` advances to another. -/
theorem advance (B D : ℕ) (h : B + 18 ≤ 2 * D) :
    ∃ B' D', B' + 18 ≤ 2 * D' ∧ (⟨0, B, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, B', 0, D', 0⟩ := by
  rcases Nat.even_or_odd B with ⟨K, hK⟩ | ⟨K, hK⟩
  · obtain ⟨M, hM⟩ : ∃ M, D = M + K := ⟨D - K, by omega⟩
    obtain ⟨B', D', hinv, htr⟩ := regen0 M (by omega)
    refine ⟨B', D', hinv, ?_⟩
    have hb := bdrain K 0 M
    rw [show 0 + 2 * K = B from by omega, show M + K = D from by omega] at hb
    exact stepStar_stepPlus_stepPlus hb htr
  · obtain ⟨M, hM⟩ : ∃ M, D = M + K := ⟨D - K, by omega⟩
    obtain ⟨B', D', hinv, htr⟩ := regen1 M (by omega)
    refine ⟨B', D', hinv, ?_⟩
    have hb := bdrain K 1 M
    rw [show 1 + 2 * K = B from by omega, show M + K = D from by omega] at hb
    exact stepStar_stepPlus_stepPlus hb htr

/-- Opening: `c₀` reaches the first canonical top `(0,4,0,11,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 4, 0, 11, 0⟩ : Q) := by
  execute fm 83

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ B D, B + 18 ≤ 2 * D ∧ q = (⟨0, B, 0, D, 0⟩ : Q))
  · rintro q ⟨B, D, hBD, rfl⟩
    obtain ⟨B', D', hinv, htr⟩ := advance B D hBD
    exact ⟨⟨0, B', 0, D', 0⟩, ⟨B', D', hinv, rfl⟩, htr⟩
  · exact ⟨4, 11, by norm_num, rfl⟩

end Sz23_694_unofficial_49
