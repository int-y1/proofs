import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #595: [9/10, 1/21, 4/3, 11/2, 245/11, 2/7]

Vector representation:
```
-1  2 -1  0  0
 0 -1  0 -1  0
 2 -1  0  0  0
-1  0  0  0  1
 0  0  1  2 -1
 1  0  0 -1  0
```

This Fractran program doesn't halt.

This machine is #594 with fractions `11/2` and `4/3` swapped, which only flips the
priority of the two drain rules; the reachable orbit and its canonical family are
identical. The orbit settles into canonical states `(0, 0, 0, 0, e)` whose `e` value
runs through `1, 2, 4, 5, 7, 8, 10, ...` (skipping multiples of 3). Each macro first
spreads `e` into `(c, d) = (e, 2e)` via rule R5, drains the pair down with rounds that
remove `(1, 3)` from `(c, d)`, then funnels the residue back into `e` — here register
`b` empties into `a` first (rule R3) and only then does `a` empty into `e` (rule R4),
the reverse order from #594 — while the conserved quantity `a + 2b + 3c + e` fixes the
output. From `e = 3k+1` the machine reaches `e = 3k+2`, and from `e = 3k+2` it reaches
`e = 3(k+1)+1`, so `e` grows without bound and the program never halts.

Author: Claude
Tokens used: 58918
-/

namespace Sz23_694_unofficial_595

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase 1: rule R5 spreads register `e` into `c` (`+1` each) and `d` (`+2` each). -/
theorem phase1 : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + e, d + 2*e, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+2))
    rw [show (c+1)+e = c+(e+1) from by ring, show (d+2)+2*e = d+2*(e+1) from by ring]; finish

/-- One drain round (R6,R1,R2,R2) removes `1` from `c` and `3` from `d`. -/
theorem round2 (C D : ℕ) : (⟨0, 0, C+1, D+3, 0⟩ : Q) [fm]⊢* ⟨0, 0, C, D, 0⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Repeated drain rounds bring `c` and `d` down together. -/
theorem round2_chain : ∀ m C D, (⟨0, 0, C+m, D+3*m, 0⟩ : Q) [fm]⊢* ⟨0, 0, C, D, 0⟩ := by
  intro m; induction m with
  | zero => intro C D; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ m ih =>
    intro C D
    rw [show C+(m+1) = (C+m)+1 from by ring, show D+3*(m+1) = (D+3*m)+3 from by ring]
    apply stepStar_trans (round2 (C+m) (D+3*m))
    exact ih C D

/-- Rule R3 drains register `b` into register `a` (each unit of `b` adds `2` to `a`). -/
theorem drainB : ∀ b a e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 2*b, 0, 0, 0, e⟩ := by
  intro b; induction b with
  | zero => intro a e; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ b ih =>
    intro a e
    step fm
    apply stepStar_trans (ih (a+2) e)
    rw [show (a+2)+2*b = a+2*(b+1) from by ring]; finish

/-- Rule R4 drains register `a` into register `e` (with `b = c = d = 0`). -/
theorem drainA : ∀ a e, (⟨a, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e+a⟩ := by
  intro a; induction a with
  | zero => intro e; simp only [Nat.add_zero]; finish
  | succ a ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e+1))
    rw [show (e+1)+a = e+(a+1) from by ring]; finish

/-- Drain registers `b` then `a` fully into `e`: each unit of `b` contributes `2`. -/
theorem drain_full : ∀ b a e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e + a + 2*b⟩ := by
  intro b a e
  apply stepStar_trans (drainB b a e)
  have h := drainA (a+2*b) e
  rw [show e+(a+2*b) = e+a+2*b from by ring] at h; exact h

/-- One c-drain round (R1,R1,R3) removes `2` from `c` and adds `3` to `b`. -/
theorem cround (B C : ℕ) : (⟨2, B, C+2, 0, 0⟩ : Q) [fm]⊢* ⟨2, B+3, C, 0, 0⟩ := by
  step fm; step fm; step fm; finish

/-- Drain register `c` (with `a = 2`) fully into `e`, ending all-but-`e` at zero. -/
theorem fulldrain : ∀ c B, (⟨2, B, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 2 + 2*B + 3*c⟩ := by
  intro c; induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro B
    match c with
    | 0 =>
      have h := drain_full B 2 0
      rw [show (0:ℕ)+2+2*B = 2+2*B+3*0 from by ring] at h; exact h
    | 1 =>
      step fm
      have h := drain_full (B+2) 1 0
      rw [show (0:ℕ)+1+2*(B+2) = 2+2*B+3*1 from by ring] at h; exact h
    | (c+2) =>
      apply stepStar_trans (cround B c)
      have h := ih c (by omega) (B+3)
      rw [show 2+2*(B+3)+3*c = 2+2*B+3*(c+2) from by ring] at h; exact h

/-- Canonical step from `e = 3k+1`: increases `e` by 1. -/
theorem transA (k : ℕ) : (⟨0, 0, 0, 0, 3*k+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*k+2⟩ := by
  have p1 : (⟨0, 0, 0, 0, 3*k+1⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+1, 6*k+2, 0⟩ := by
    have h := phase1 (3*k+1) 0 0
    rw [show (0:ℕ)+(3*k+1) = 3*k+1 from by ring, show (0:ℕ)+2*(3*k+1) = 6*k+2 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 3*k+1, 6*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, k+1, 2, 0⟩ := by
    have h := round2_chain (2*k) (k+1) 2
    rw [show (k+1)+2*k = 3*k+1 from by ring, show 2+3*(2*k) = 6*k+2 from by ring] at h
    exact h
  have p3 : (⟨0, 0, k+1, 2, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, k, 0, 0⟩ := by
    execute fm 4
  have p4 : (⟨2, 0, k, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*k+2⟩ := by
    have h := fulldrain k 0
    rw [show 2+2*0+3*k = 3*k+2 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Canonical step from `e = 3k+2`: increases `e` by 2. -/
theorem transB (k : ℕ) : (⟨0, 0, 0, 0, 3*k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*k+4⟩ := by
  have p1 : (⟨0, 0, 0, 0, 3*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+2, 6*k+4, 0⟩ := by
    have h := phase1 (3*k+2) 0 0
    rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring, show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 3*k+2, 6*k+4, 0⟩ : Q) [fm]⊢* ⟨0, 0, k+1, 1, 0⟩ := by
    have h := round2_chain (2*k+1) (k+1) 1
    rw [show (k+1)+(2*k+1) = 3*k+2 from by ring, show 1+3*(2*k+1) = 6*k+4 from by ring] at h
    exact h
  have p3 : (⟨0, 0, k+1, 1, 0⟩ : Q) [fm]⊢⁺ ⟨2, 1, k, 0, 0⟩ := by
    execute fm 3
  have p4 : (⟨2, 1, k, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*k+4⟩ := by
    have h := fulldrain k 1
    rw [show 2+2*1+3*k = 3*k+4 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Two canonical steps map the canonical family `e = 3k+1` to `e = 3(k+1)+1`. -/
theorem main_trans (k : ℕ) :
    (⟨0, 0, 0, 0, 3*k+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*(k+1)+1⟩ := by
  rw [show 3*(k+1)+1 = 3*k+4 from by ring]
  exact stepPlus_trans (transA k) (transB k)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 0, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨0, 0, 0, 0, 3*k+1⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩

end Sz23_694_unofficial_595
