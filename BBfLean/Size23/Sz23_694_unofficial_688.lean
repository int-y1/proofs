import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #688: [99/35, 275/39, 14/3, 13/11, 33/2]

Vector representation:
```
 0  2 -1 -1  1  0
 0 -1  2  0  1 -1
 1 -1  0  1  0  0
 0  0  0  0 -1  1
-1  1  0  0  1  0
```

This Fractran program doesn't halt.

## Orbit structure

From `c₀` the orbit settles into a canonical family `(a, 0, 0, d, e, 0)` with
`d+1 ≤ e ≤ 2d-1`. One macro-step maps `(a, d, e) ↦ (a+3e, d+e+1, 3e+1)`, so `e`
grows by the clean recurrence `e ↦ 3e+1` and the state grows without bound. The
macro decomposes into phases: `phaseA` drains `e` into `f` via `R4`; a single `R5`
seeds `b`; `phase1` runs `⌊d/2⌋` `R2,R1,R1` super-rounds to drain `d`; `phase2`
drains the copied `f` via `R2` while pumping `c`; `phase3` drains `c` via `R3,R1`
pairs pumping `a`; and `phase4` folds the remaining `b` into `a` and `d` via `R3`.
Three linear quantities `a+b+2c+3f`, `b+c+d+f`, `c+e+3f` are conserved across the
middle phases, which pins the next canonical state exactly. The macro splits on the
parity of `d` (`phase1_even`/`phase1_odd`). The invariant `d+1 ≤ e ≤ 2d-1` (with
`a ≥ 1`) is preserved by both branches, so `progress_nonhalt` closes the goal.

Author: Claude
Tokens used: 161166
-/

namespace Sz23_694_unofficial_688

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e, f⟩ => some ⟨a, b+2, c, d, e+1, f⟩
  | ⟨a, b+1, c, d, e, f+1⟩ => some ⟨a, b, c+2, d, e+1, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d, e, f+1⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c, d, e+1, f⟩
  | _ => none

/-- Phase A (`R4` repeated): with `b = c = 0`, drain `e` into `f`. -/
theorem phaseA : ∀ e a d f, (⟨a, 0, 0, d, e, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0, f+e⟩ := by
  intro e; induction e with
  | zero => intro a d f; rw [show f+0 = f from by ring]; finish
  | succ e ih =>
    intro a d f
    step fm
    apply stepStar_trans (ih a d (f+1))
    rw [show (f+1)+e = f+(e+1) from by ring]; finish

/-- Phase 1, even branch (`R2,R1,R1` super-round repeated): drains `d = 2k` fully. -/
theorem phase1_even : ∀ k a b e f,
    (⟨a, b+1, 0, 2*k, e, f+k⟩ : Q) [fm]⊢* ⟨a, b+1+3*k, 0, 0, e+3*k, f⟩ := by
  intro k; induction k with
  | zero =>
    intro a b e f
    simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a b e f
    rw [show 2*(k+1) = 2*k+2 from by ring, show f+(k+1) = f+k+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih a (b+3) (e+3) f)
    rw [show (b+3)+1+3*k = b+1+3*(k+1) from by ring,
        show (e+3)+3*k = e+3*(k+1) from by ring]; finish

/-- Phase 1, odd branch: drains `d = 2k+1` down to `d = 0`, leaving `c = 1`. -/
theorem phase1_odd : ∀ k a b e f,
    (⟨a, b+1, 0, 2*k+1, e, f+k+1⟩ : Q) [fm]⊢* ⟨a, b+3*k+2, 1, 0, e+3*k+2, f⟩ := by
  intro k; induction k with
  | zero =>
    intro a b e f
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    step fm
    step fm
    finish
  | succ k ih =>
    intro a b e f
    rw [show 2*(k+1)+1 = 2*k+3 from by ring, show f+(k+1)+1 = f+k+2 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih a (b+3) (e+3) f)
    rw [show (b+3)+3*k+2 = b+3*(k+1)+2 from by ring,
        show (e+3)+3*k+2 = e+3*(k+1)+2 from by ring]; finish

/-- Phase 2 (`R2` repeated, `d = 0`): drain `f`, pumping `c`. -/
theorem phase2 : ∀ f a b c e,
    (⟨a, b+f, c, 0, e, f⟩ : Q) [fm]⊢* ⟨a, b, c+2*f, 0, e+f, 0⟩ := by
  intro f; induction f with
  | zero =>
    intro a b c e
    simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ f ih =>
    intro a b c e
    rw [show b+(f+1) = (b+f)+1 from by ring]
    step fm
    apply stepStar_trans (ih a b (c+2) (e+1))
    rw [show (c+2)+2*f = c+2*(f+1) from by ring, show (e+1)+f = e+(f+1) from by ring]; finish

/-- Phase 3 (`R3,R1` pairs, `d = f = 0`): drain `c`, pumping `a` and `b`. -/
theorem phase3 : ∀ c a b e,
    (⟨a, b+1, c, 0, e, 0⟩ : Q) [fm]⊢* ⟨a+c, b+1+c, 0, 0, e+c, 0⟩ := by
  intro c; induction c with
  | zero =>
    intro a b e
    simp only [Nat.add_zero]; finish
  | succ c ih =>
    intro a b e
    step fm
    step fm
    apply stepStar_trans (ih (a+1) (b+1) (e+1))
    rw [show (a+1)+c = a+(c+1) from by ring, show (b+1)+1+c = b+1+(c+1) from by ring,
        show (e+1)+c = e+(c+1) from by ring]; finish

/-- Phase 4 (`R3` repeated, `c = f = 0`): fold `b` into `a` and `d`. -/
theorem phase4 : ∀ b a d e,
    (⟨a, b, 0, d, e, 0⟩ : Q) [fm]⊢* ⟨a+b, 0, 0, d+b, e, 0⟩ := by
  intro b; induction b with
  | zero =>
    intro a d e
    simp only [Nat.add_zero]; finish
  | succ b ih =>
    intro a d e
    step fm
    apply stepStar_trans (ih (a+1) (d+1) e)
    rw [show (a+1)+b = a+(b+1) from by ring, show (d+1)+b = d+(b+1) from by ring]; finish

/-- Macro, `d` even (`d = 2k`, `e = k+g`, `3k = g+h`). -/
theorem Meven : ∀ a k g h, 3*k = g+h →
    (⟨a+1, 0, 0, 2*k, k+g, 0⟩ : Q) [fm]⊢⁺
      ⟨a+1+3*(k+g), 0, 0, 3*k+g+1, 3*k+3*g+1, 0⟩ := by
  intro a k g h hgh
  apply stepStar_stepPlus_stepPlus (phaseA (k+g) (a+1) (2*k) 0)
  simp only [Nat.zero_add]
  step fm
  nth_rewrite 1 [show k+g = g+k from by ring]
  apply stepStar_trans (phase1_even k a 0 1 g)
  simp only [Nat.zero_add]
  nth_rewrite 1 [show (1:ℕ)+3*k = (1+h)+g from by omega]
  apply stepStar_trans (phase2 g a (1+h) 0 (1+3*k))
  simp only [Nat.zero_add]
  nth_rewrite 1 [show (1:ℕ)+h = h+1 from by ring]
  apply stepStar_trans (phase3 (2*g) a h (1+3*k+g))
  apply stepStar_trans (phase4 (h+1+2*g) (a+2*g) 0 (1+3*k+g+2*g))
  rw [show a+2*g+(h+1+2*g) = a+1+3*(k+g) from by omega,
      show (0:ℕ)+(h+1+2*g) = 3*k+g+1 from by omega,
      show 1+3*k+g+2*g = 3*k+3*g+1 from by omega]; finish

/-- Macro, `d` odd (`d = 2k+1`, `e = k+1+g`, `3k = g+h`). -/
theorem Modd : ∀ a k g h, 3*k = g+h →
    (⟨a+1, 0, 0, 2*k+1, k+1+g, 0⟩ : Q) [fm]⊢⁺
      ⟨a+1+3*(k+1+g), 0, 0, 3*k+g+3, 3*k+3*g+4, 0⟩ := by
  intro a k g h hgh
  apply stepStar_stepPlus_stepPlus (phaseA (k+1+g) (a+1) (2*k+1) 0)
  simp only [Nat.zero_add]
  step fm
  nth_rewrite 1 [show k+1+g = g+k+1 from by ring]
  apply stepStar_trans (phase1_odd k a 0 1 g)
  simp only [Nat.zero_add]
  rw [show (1:ℕ)+3*k+2 = 3*k+3 from by ring, show 3*k+2 = (h+2)+g from by omega]
  apply stepStar_trans (phase2 g a (h+2) 1 (3*k+3))
  nth_rewrite 1 [show h+2 = (h+1)+1 from by ring]
  apply stepStar_trans (phase3 (1+2*g) a (h+1) (3*k+3+g))
  apply stepStar_trans (phase4 (h+1+1+(1+2*g)) (a+(1+2*g)) 0 (3*k+3+g+(1+2*g)))
  rw [show a+(1+2*g)+(h+1+1+(1+2*g)) = a+1+3*(k+1+g) from by omega,
      show (0:ℕ)+(h+1+1+(1+2*g)) = 3*k+g+3 from by omega,
      show 3*k+3+g+(1+2*g) = 3*k+3*g+4 from by omega]; finish

/-- Invariant predicate: canonical `(a,0,0,d,e,0)` with `a ≥ 1` and `d+1 ≤ e ≤ 2d-1`. -/
def P (q : Q) : Prop := ∃ a d e, q = (⟨a, 0, 0, d, e, 0⟩ : Q) ∧ 1 ≤ a ∧ d+1 ≤ e ∧ e+1 ≤ 2*d

/-- Every canonical state in the invariant reaches the next, staying in the invariant. -/
theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨a, d, e, rfl, ha, hde, he2d⟩ := hq
  obtain ⟨A, rfl⟩ : ∃ A, a = A+1 := ⟨a-1, by omega⟩
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- d = k+k = 2k
    have hk2 : d = 2*k := by omega
    obtain ⟨g, hg⟩ : ∃ g, e = k+g := ⟨e-k, by omega⟩
    obtain ⟨h, hh⟩ : ∃ h, 3*k = g+h := ⟨3*k-g, by omega⟩
    refine ⟨⟨A+1+3*(k+g), 0, 0, 3*k+g+1, 3*k+3*g+1, 0⟩,
      ⟨A+1+3*(k+g), 3*k+g+1, 3*k+3*g+1, rfl, by omega, by omega, by omega⟩, ?_⟩
    rw [hk2, hg]
    exact Meven A k g h hh
  · -- d = 2k+1
    obtain ⟨g, hg⟩ : ∃ g, e = k+1+g := ⟨e-k-1, by omega⟩
    obtain ⟨h, hh⟩ : ∃ h, 3*k = g+h := ⟨3*k-g, by omega⟩
    refine ⟨⟨A+1+3*(k+1+g), 0, 0, 3*k+g+3, 3*k+3*g+4, 0⟩,
      ⟨A+1+3*(k+1+g), 3*k+g+3, 3*k+3*g+4, rfl, by omega, by omega, by omega⟩, ?_⟩
    rw [hk, hg]
    exact Modd A k g h hh

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨4, 0, 0, 3, 4, 0⟩ : Q)) (by execute fm 11)
  exact progress_nonhalt P progress ⟨4, 3, 4, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_688
