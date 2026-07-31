import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #542: [7/45, 1/847, 10/7, 891/2, 5/3]

Vector representation:
```
 0 -2 -1  1  0
 0  0  0 -1 -2
 1  0  1 -1  0
-1  4  0  0  1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(a, b, 0, 0, 0)` where `a` is a
growing "size" register and `b ∈ {2, 3}` is a small carry (or `a = 0` with `b ≥ 3` at the
"peak" states).  Restricting to a single residue the map on `a` looks Collatz-like (ratios
near `5/4`), but on the full family the machine advances by a clean affine odometer.  Each
macro-step first drains `a` into `b` and `e` via `R4` (giving `(0, b+4a, 0, 0, a)`), then
`R5,R1,R2` rounds halve `e` back down (`b -= 3, e -= 2` per round), and finally an
`R3,R1` climb rebuilds `a` while the leftover of `b` selects the next carry.  Writing the
size with an explicit parity, `(2m, b) ↦ (0, b+5m)`, `(2k+1, b) ↦ (≈(b+5k)/2, {2,3})`,
and the peak `(0, B) ↦ (≈B/2, {2,3})`.  The measure `2a+b` strictly increases at every
macro-step, so the canonical family is closed and the machine runs forever.

## Proof structure

`r4chain`, `rounds`, `climb0`/`climb1` are the induction-proven phase lemmas.  `macro_even`
handles even `a`, `macro_odd_pre` + `oddtail0`/`oddtail1` handle odd `a`, and
`a0_odd`/`a0_even` handle the `a = 0` peak states.  `advance` dispatches on the parities of
`a` (or `b`) and `progress_nonhalt` turns the covered transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 154795
-/

namespace Sz23_694_unofficial_542

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+2⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+4, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- `R4` repeated: all of `a` is drained, moving `4` into `b` and `1` into `e` each time. -/
theorem r4chain : ∀ n b e, (⟨n, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 4 * n, 0, 0, e + n⟩ := by
  intro n; induction n with
  | zero => intro b e; rw [show b + 4 * 0 = b from by ring, show e + 0 = e from by ring]; finish
  | succ n ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 4) (e + 1))
    rw [show b + 4 + 4 * n = b + 4 * (n + 1) from by ring,
      show e + 1 + n = e + (n + 1) from by ring]; finish

/-- `R2` fires for any (stuck) `b` when `a = 0`, `c = 0`, `d = 1`, `e ≥ 2`. -/
theorem stepR2 (b e : ℕ) : (⟨0, b, 0, 1, e + 2⟩ : Q) [fm]⊢ ⟨0, b, 0, 0, e⟩ := by
  rcases b with _ | _ | b <;> rfl

/-- `R5,R1,R2` rounds: each round removes `3` from `b` and `2` from `e`. -/
theorem rounds : ∀ n b e, (⟨0, 3 * n + b, 0, 0, 2 * n + e⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, e⟩ := by
  intro n; induction n with
  | zero => intro b e; rw [show 3 * 0 + b = b from by ring, show 2 * 0 + e = e from by ring]; finish
  | succ n ih =>
    intro b e
    rw [show 3 * (n + 1) + b = (3 * n + b) + 3 from by ring,
      show 2 * (n + 1) + e = (2 * n + e) + 2 from by ring]
    step fm; step fm
    apply stepStar_trans (step_stepStar (stepR2 (3 * n + b) (2 * n + e)))
    exact ih b e

/-- `R3,R1` climb with `e = 0`: each pair moves one unit of `b` (halved) into `a`. -/
theorem climb0 : ∀ n a b, (⟨a, 2 * n + b, 0, 1, 0⟩ : Q) [fm]⊢* ⟨a + n, b, 0, 1, 0⟩ := by
  intro n; induction n with
  | zero => intro a b; rw [show 2 * 0 + b = b from by ring, show a + 0 = a from by ring]; finish
  | succ n ih =>
    intro a b
    rw [show 2 * (n + 1) + b = (2 * n + b) + 2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a + 1) b)
    rw [show a + 1 + n = a + (n + 1) from by ring]; finish

/-- `R3,R1` climb with `e = 1`. -/
theorem climb1 : ∀ n a b, (⟨a, 2 * n + b, 0, 1, 1⟩ : Q) [fm]⊢* ⟨a + n, b, 0, 1, 1⟩ := by
  intro n; induction n with
  | zero => intro a b; rw [show 2 * 0 + b = b from by ring, show a + 0 = a from by ring]; finish
  | succ n ih =>
    intro a b
    rw [show 2 * (n + 1) + b = (2 * n + b) + 2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a + 1) b)
    rw [show a + 1 + n = a + (n + 1) from by ring]; finish

/-- Even-`a` macro: `(2m+2, b) ↦ (0, b + 5m + 5)`. -/
theorem macro_even (m b : ℕ) : (⟨2 * m + 2, b, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, b + 5 * m + 5, 0, 0, 0⟩ := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 from by ring]
  step fm
  apply stepStar_trans (r4chain (2 * m + 1) (b + 4) 1)
  rw [show b + 4 + 4 * (2 * m + 1) = 3 * (m + 1) + (b + 5 * m + 5) from by ring,
    show 1 + (2 * m + 1) = 2 * (m + 1) + 0 from by ring]
  exact rounds (m + 1) (b + 5 * m + 5) 0

/-- Odd-`a` climb-in: `(2k+1, b) ↦ (0, b + 5k + 4, 0, 0, 1)` (before the odometer tail). -/
theorem macro_odd_pre (k b : ℕ) : (⟨2 * k + 1, b, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, b + 5 * k + 4, 0, 0, 1⟩ := by
  step fm
  apply stepStar_trans (r4chain (2 * k) (b + 4) 1)
  rw [show b + 4 + 4 * (2 * k) = 3 * k + (b + 5 * k + 4) from by ring,
    show 1 + 2 * k = 2 * k + 1 from by ring]
  exact rounds k (b + 5 * k + 4) 1

/-- Odometer tail, even leftover: `(0, 2p+3, 0, 0, 1) ↦ (p, 2)`. -/
theorem oddtail0 (p : ℕ) : (⟨0, 2 * p + 3, 0, 0, 1⟩ : Q) [fm]⊢⁺ ⟨p, 2, 0, 0, 0⟩ := by
  step fm; step fm
  apply stepStar_trans (climb1 p 0 0)
  rw [show 0 + p = p from by ring]
  step fm; step fm; step fm; step fm; finish

/-- Odometer tail, odd leftover: `(0, 2p+4, 0, 0, 1) ↦ (p, 3)`. -/
theorem oddtail1 (p : ℕ) : (⟨0, 2 * p + 4, 0, 0, 1⟩ : Q) [fm]⊢⁺ ⟨p, 3, 0, 0, 0⟩ := by
  step fm; step fm
  apply stepStar_trans (climb1 p 0 1)
  rw [show 0 + p = p from by ring]
  step fm; step fm; step fm; step fm; finish

/-- Peak macro, odd `b`: `(0, 2m+3) ↦ (m+1, 2)`. -/
theorem a0_odd (m : ℕ) : (⟨0, 2 * m + 3, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨m + 1, 2, 0, 0, 0⟩ := by
  step fm; step fm
  apply stepStar_trans (climb0 m 0 0)
  rw [show 0 + m = m from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Peak macro, even `b`: `(0, 2m+4) ↦ (m+1, 3)`. -/
theorem a0_even (m : ℕ) : (⟨0, 2 * m + 4, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨m + 1, 3, 0, 0, 0⟩ := by
  step fm; step fm
  apply stepStar_trans (climb0 m 0 1)
  rw [show 0 + m = m from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Every canonical state `(a, b, 0, 0, 0)` in the reachable family advances to another. -/
theorem advance (a b : ℕ)
    (h : (a = 0 ∧ 3 ≤ b) ∨ (1 ≤ a ∧ (b = 2 ∨ b = 3))) :
    ∃ a' b', ((a' = 0 ∧ 3 ≤ b') ∨ (1 ≤ a' ∧ (b' = 2 ∨ b' = 3))) ∧
      (⟨a, b, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a', b', 0, 0, 0⟩ := by
  rcases h with ⟨rfl, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' b
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      refine ⟨m + 1, 3, Or.inr ⟨by omega, Or.inr rfl⟩, ?_⟩
      rw [show 2 * (m + 2) = 2 * m + 4 from by ring]
      exact a0_even m
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨m + 1, 2, Or.inr ⟨by omega, Or.inl rfl⟩, ?_⟩
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 from by ring]
      exact a0_odd m
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' a
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      refine ⟨0, b + 5 * m + 5, Or.inl ⟨rfl, by omega⟩, ?_⟩
      rw [show 2 * (m + 1) = 2 * m + 2 from by ring]
      exact macro_even m b
    · obtain ⟨p, hp | hp⟩ := Nat.even_or_odd' (b + 5 * k)
      · refine ⟨p, 3, Or.inr ⟨?_, Or.inr rfl⟩, ?_⟩
        · rcases hb with rfl | rfl <;> omega
        · apply stepPlus_trans (macro_odd_pre k b)
          rw [show b + 5 * k + 4 = 2 * p + 4 from by omega]
          exact oddtail1 p
      · refine ⟨p + 1, 2, Or.inr ⟨by omega, Or.inl rfl⟩, ?_⟩
        apply stepPlus_trans (macro_odd_pre k b)
        rw [show b + 5 * k + 4 = 2 * (p + 1) + 3 from by omega]
        exact oddtail0 (p + 1)

/-- Opening: `c₀` reaches the first canonical state `(0, 3, 0, 0, 0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 3, 0, 0, 0⟩ : Q) := by execute fm 7

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ a b, q = (⟨a, b, 0, 0, 0⟩ : Q) ∧
    ((a = 0 ∧ 3 ≤ b) ∨ (1 ≤ a ∧ (b = 2 ∨ b = 3))))
  · rintro q ⟨a, b, rfl, hP⟩
    obtain ⟨a', b', hP', htr⟩ := advance a b hP
    exact ⟨⟨a', b', 0, 0, 0⟩, ⟨a', b', rfl, hP'⟩, htr⟩
  · exact ⟨0, 3, rfl, Or.inl ⟨rfl, by norm_num⟩⟩

end Sz23_694_unofficial_542
