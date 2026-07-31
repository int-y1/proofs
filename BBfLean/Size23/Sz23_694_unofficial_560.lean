import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #560: [77/15, 297/14, 22/3, 5/11, 9/2]

Vector representation:
```
 0 -1 -1  1  1
-1  3  0 -1  1
 1 -1  0  0  1
 0  0  1  0 -1
-1  2  0  0  0
```

This Fractran program doesn't halt.

This machine is the cyclic register-relabel `(a,b,c,d,e) ↦ (e,a,b,c,d)` of the
already-proven #293, i.e. `fm₅₆₀ ∘ σ = σ ∘ fm₂₉₃`, so the whole non-halting argument
ports positionally. The reachable orbit returns to the canonical family
`(m,0,0,0,n)` (only registers `a,e` nonzero), and one macro-step maps
`(n,m) ⊢⁺ (4n+2, m+n+1)`. Each macro drains `e` into `c` (`R4`), fires `R5`, then
runs a `c`-drain built from "super-rounds" (`R1,R3,R3,R3` under this labeling, each
consuming `3` of `c` and `1` of `a` while producing `2` of `d` and `4` of `e`),
whose tail depends on `n mod 3`, and finally a combined `R2/R3` drain of `d` and `b`
into `e,a`. The invariant `n+2 ≤ 3m` is preserved (`n'+2 = 4n+4 ≤ 3m+3n+3 = 3m'`),
so the counter never runs out and the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 85107
-/

namespace Sz23_694_unofficial_560

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-- Phase 1 (`R4`): drain register `e` into register `c`. -/
theorem drainD : ∀ D b m, (⟨m, 0, b, 0, D⟩ : Q) [fm]⊢* ⟨m, 0, b + D, 0, 0⟩ := by
  intro D; induction D with
  | zero => intro b m; rw [show b + 0 = b from by ring]; exists 0
  | succ D ih =>
    intro b m
    step fm
    apply stepStar_trans (ih (b + 1) m)
    rw [show (b + 1) + D = b + (D + 1) from by ring]; finish

/-- Opening two `R3` steps after the `R5`. -/
theorem open2 : ∀ b e, (⟨e, 2, b + 2, 0, 0⟩ : Q) [fm]⊢* ⟨e, 0, b, 2, 2⟩ := by
  intro b e
  step fm; step fm; finish

/-- One super-round: removes `3` from `c` and `1` from `a`, adds `2`
to `d` and `4` to `e`. -/
theorem sr1 : ∀ b c d e, (⟨e + 1, 0, b + 3, c + 1, d⟩ : Q) [fm]⊢* ⟨e, 0, b, c + 3, d + 4⟩ := by
  intro b c d e
  step fm; step fm; step fm; step fm
  rw [show c + 3 = c + 1 + 1 + 1 from by ring, show d + 4 = d + 1 + 1 + 1 + 1 from by ring]
  finish

/-- `j` super-rounds chained together. -/
theorem srun : ∀ j b c d e,
    (⟨e + j, 0, 3 * j + b, c + 1, d⟩ : Q) [fm]⊢* ⟨e, 0, b, c + 1 + 2 * j, d + 4 * j⟩ := by
  intro j; induction j with
  | zero =>
    intro b c d e
    rw [show 3 * 0 + b = b from by ring, show c + 1 + 2 * 0 = c + 1 from by ring,
        show d + 4 * 0 = d from by ring, show e + 0 = e from by ring]
    exists 0
  | succ j ih =>
    intro b c d e
    rw [show 3 * (j + 1) + b = (3 * j + b) + 3 from by ring,
        show e + (j + 1) = (e + j) + 1 from by ring]
    apply stepStar_trans (sr1 (3 * j + b) c d (e + j))
    rw [show c + 3 = (c + 2) + 1 from by ring]
    apply stepStar_trans (ih b (c + 2) (d + 4) e)
    rw [show (c + 2) + 1 + 2 * j = c + 1 + 2 * (j + 1) from by ring,
        show (d + 4) + 4 * j = d + 4 * (j + 1) from by ring]
    finish

/-- Combined drain (`R2`/`R3`): drains `d` (into `b,e`, using `a`) and then `b`
(into `e,a`), landing on a canonical `(·,0,0,0,·)`. Provable as long as the counter
never hits zero while `d` remains, i.e. `d = 0 ∨ 1 ≤ b + a`. -/
theorem cd : ∀ M a c d e, a + 4 * c = M → (c = 0 ∨ 1 ≤ a + e) →
    (⟨e, a, 0, c, d⟩ : Q) [fm]⊢* ⟨e + a + 2 * c, 0, 0, 0, d + a + 4 * c⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M IH
  intro a c d e hM hpre
  rcases c with _ | c'
  · -- c = 0
    rcases a with _ | a'
    · -- a = 0, c = 0 : done
      rw [show d + 0 + 4 * 0 = d from by ring, show e + 0 + 2 * 0 = e from by ring]
      exists 0
    · -- a = a'+1, c = 0 : R3
      step fm
      have h := IH (a' + 4 * 0) (by omega) a' 0 (d + 1) (e + 1) rfl (by omega)
      apply stepStar_trans h
      rw [show (d + 1) + a' + 4 * 0 = d + (a' + 1) + 4 * 0 from by ring,
          show (e + 1) + a' + 2 * 0 = e + (a' + 1) + 2 * 0 from by ring]
      finish
  · -- c = c'+1
    rcases e with _ | e'
    · -- e = 0 : need a ≥ 1 (from hpre)
      have ha : 1 ≤ a := by omega
      rcases a with _ | a'
      · omega
      · -- R3
        step fm
        have h := IH (a' + 4 * (c' + 1)) (by omega) a' (c' + 1) (d + 1) 1 rfl (by omega)
        apply stepStar_trans h
        rw [show (d + 1) + a' + 4 * (c' + 1) = d + (a' + 1) + 4 * (c' + 1) from by ring,
            show (1 : ℕ) + a' + 2 * (c' + 1) = 0 + (a' + 1) + 2 * (c' + 1) from by ring]
        finish
    · -- e = e'+1 : R2
      step fm
      have h := IH ((a + 3) + 4 * c') (by omega) (a + 3) c' (d + 1) e' rfl (by omega)
      apply stepStar_trans h
      rw [show (d + 1) + (a + 3) + 4 * c' = d + a + 4 * (c' + 1) from by ring,
          show e' + (a + 3) + 2 * c' = (e' + 1) + a + 2 * (c' + 1) from by ring]
      finish

/-- The macro-step on the canonical family. -/
theorem mainStep : ∀ n m, 2 ≤ n → n + 2 ≤ 3 * m →
    (⟨m, 0, 0, 0, n⟩ : Q) [fm]⊢⁺ ⟨m + n + 1, 0, 0, 0, 4 * n + 2⟩ := by
  intro n m hn hm
  obtain ⟨k, r, hn3, hr⟩ : ∃ k r, n = 3 * k + r + 2 ∧ r < 3 :=
    ⟨(n - 2) / 3, (n - 2) % 3, by omega, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g, m = k + 2 + g := ⟨m - k - 2, by omega⟩
  subst hn3 hg
  -- phase 1 : drain e into c
  have h1 : (⟨k + 2 + g, 0, 0, 0, 3 * k + r + 2⟩ : Q) [fm]⊢* ⟨k + 2 + g, 0, 3 * k + r + 2, 0, 0⟩ := by
    have h := drainD (3 * k + r + 2) 0 (k + 2 + g)
    rwa [show 0 + (3 * k + r + 2) = 3 * k + r + 2 from by ring] at h
  -- R5
  have h2 : (⟨k + 2 + g, 0, 3 * k + r + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨k + 1 + g, 2, 3 * k + r + 2, 0, 0⟩ := by
    rw [show k + 2 + g = (k + 1 + g) + 1 from by ring]
    exact step_stepPlus rfl
  -- open2
  have h3 : (⟨k + 1 + g, 2, 3 * k + r + 2, 0, 0⟩ : Q) [fm]⊢* ⟨k + 1 + g, 0, 3 * k + r, 2, 2⟩ :=
    open2 (3 * k + r) (k + 1 + g)
  -- super-rounds
  have h4 : (⟨k + 1 + g, 0, 3 * k + r, 2, 2⟩ : Q) [fm]⊢* ⟨g + 1, 0, r, 2 + 2 * k, 2 + 4 * k⟩ := by
    have h := srun k r 1 2 (g + 1)
    rw [show (g + 1) + k = k + 1 + g from by ring, show (1 : ℕ) + 1 + 2 * k = 2 + 2 * k from by ring,
        show (1 : ℕ) + 1 = 2 from by ring] at h
    exact h
  interval_cases r
  · -- r = 0
    have h5 : (⟨g + 1, 0, 0, 2 + 2 * k, 2 + 4 * k⟩ : Q) [fm]⊢*
        ⟨(k + 2 + g) + (3 * k + 0 + 2) + 1, 0, 0, 0, 4 * (3 * k + 0 + 2) + 2⟩ := by
      have h := cd (0 + 4 * (2 + 2 * k)) 0 (2 + 2 * k) (2 + 4 * k) (g + 1) rfl (by omega)
      rw [show (2 + 4 * k) + 0 + 4 * (2 + 2 * k) = 4 * (3 * k + 0 + 2) + 2 from by ring,
          show (g + 1) + 0 + 2 * (2 + 2 * k) = (k + 2 + g) + (3 * k + 0 + 2) + 1 from by ring] at h
      exact h
    exact stepStar_stepPlus_stepPlus h1
      (stepPlus_stepStar_stepPlus h2 (stepStar_trans h3 (stepStar_trans h4 h5)))
  · -- r = 1
    have hR2 : (⟨g + 1, 0, 1, 2 + 2 * k, 2 + 4 * k⟩ : Q) [fm]⊢* ⟨g, 3, 1, 1 + 2 * k, 3 + 4 * k⟩ := by
      rw [show 2 + 2 * k = (1 + 2 * k) + 1 from by ring]
      step fm
      rw [show 2 + 4 * k + 1 = 3 + 4 * k from by ring]; finish
    have hR1 : (⟨g, 3, 1, 1 + 2 * k, 3 + 4 * k⟩ : Q) [fm]⊢* ⟨g, 2, 0, 2 + 2 * k, 4 + 4 * k⟩ := by
      step fm
      rw [show 1 + 2 * k + 1 = 2 + 2 * k from by ring, show 3 + 4 * k + 1 = 4 + 4 * k from by ring]
      finish
    have h5 : (⟨g, 2, 0, 2 + 2 * k, 4 + 4 * k⟩ : Q) [fm]⊢*
        ⟨(k + 2 + g) + (3 * k + 1 + 2) + 1, 0, 0, 0, 4 * (3 * k + 1 + 2) + 2⟩ := by
      have h := cd (2 + 4 * (2 + 2 * k)) 2 (2 + 2 * k) (4 + 4 * k) g rfl (by omega)
      rw [show (4 + 4 * k) + 2 + 4 * (2 + 2 * k) = 4 * (3 * k + 1 + 2) + 2 from by ring,
          show g + 2 + 2 * (2 + 2 * k) = (k + 2 + g) + (3 * k + 1 + 2) + 1 from by ring] at h
      exact h
    exact stepStar_stepPlus_stepPlus h1
      (stepPlus_stepStar_stepPlus h2
        (stepStar_trans h3 (stepStar_trans h4 (stepStar_trans hR2 (stepStar_trans hR1 h5)))))
  · -- r = 2
    have hR2 : (⟨g + 1, 0, 2, 2 + 2 * k, 2 + 4 * k⟩ : Q) [fm]⊢* ⟨g, 3, 2, 1 + 2 * k, 3 + 4 * k⟩ := by
      rw [show 2 + 2 * k = (1 + 2 * k) + 1 from by ring]
      step fm
      rw [show 2 + 4 * k + 1 = 3 + 4 * k from by ring]; finish
    have hR1a : (⟨g, 3, 2, 1 + 2 * k, 3 + 4 * k⟩ : Q) [fm]⊢* ⟨g, 2, 1, 2 + 2 * k, 4 + 4 * k⟩ := by
      step fm
      rw [show 1 + 2 * k + 1 = 2 + 2 * k from by ring, show 3 + 4 * k + 1 = 4 + 4 * k from by ring]
      finish
    have hR1b : (⟨g, 2, 1, 2 + 2 * k, 4 + 4 * k⟩ : Q) [fm]⊢* ⟨g, 1, 0, 3 + 2 * k, 5 + 4 * k⟩ := by
      step fm
      rw [show 2 + 2 * k + 1 = 3 + 2 * k from by ring, show 4 + 4 * k + 1 = 5 + 4 * k from by ring]
      finish
    have h5 : (⟨g, 1, 0, 3 + 2 * k, 5 + 4 * k⟩ : Q) [fm]⊢*
        ⟨(k + 2 + g) + (3 * k + 2 + 2) + 1, 0, 0, 0, 4 * (3 * k + 2 + 2) + 2⟩ := by
      have h := cd (1 + 4 * (3 + 2 * k)) 1 (3 + 2 * k) (5 + 4 * k) g rfl (by omega)
      rw [show (5 + 4 * k) + 1 + 4 * (3 + 2 * k) = 4 * (3 * k + 2 + 2) + 2 from by ring,
          show g + 1 + 2 * (3 + 2 * k) = (k + 2 + g) + (3 * k + 2 + 2) + 1 from by ring] at h
      exact h
    exact stepStar_stepPlus_stepPlus h1
      (stepPlus_stepStar_stepPlus h2
        (stepStar_trans h3
          (stepStar_trans h4 (stepStar_trans hR2 (stepStar_trans hR1a (stepStar_trans hR1b h5))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨5, 0, 0, 0, 10⟩) (by execute fm 16)
  apply progress_nonhalt (P := fun q ↦ ∃ n m, q = (⟨m, 0, 0, 0, n⟩ : Q) ∧ 2 ≤ n ∧ n + 2 ≤ 3 * m)
  · rintro c ⟨n, m, rfl, hn, hm⟩
    exact ⟨⟨m + n + 1, 0, 0, 0, 4 * n + 2⟩, ⟨4 * n + 2, m + n + 1, rfl, by omega, by omega⟩,
      mainStep n m hn hm⟩
  · exact ⟨10, 5, rfl, by omega, by omega⟩

end Sz23_694_unofficial_560
