import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #646: [9/35, 1/33, 25/3, 2/5, 847/2, 5/11]

Vector representation:
```
 0  2 -1 -1  0
 0 -1  0  0 -1
 1  0 -1  0  0
 0 -1  2  0  0
-1  0  0  1  2
 0  0  1  0 -1
```

This Fractran program doesn't halt.

The orbit settles into canonical states `(a, 0, 0, 0, 0)` whose `a` value runs
through `1, 2, 4, 5, 7, 8, ...` (skipping multiples of 3). Each macro first
spreads `a` into `(d, e) = (a, 2a)` via rule R5, drains the pair down with rounds
that remove `(1, 3)` from `(d, e)`, then funnels the residue through registers
`b, c` back into `a`; the conserved quantity fixes the output. From `a = 3k+1`
the machine reaches `a = 3k+2`, and from `a = 3k+2` it reaches `a = 3(k+1)+1`, so
`a` grows without bound and the program never halts. This machine is the
priority-swap variant of the proven #645: the fractions `25/3` and `2/5` are
swapped, flipping the relative priority of the `b → 2c` and `c → a` rules. The
canonical macro table is unchanged because the net funnel is the same; only the
intermediate order differs — here register `b` fully converts to `c` before `c`
drains into `a`, whereas #645 interleaves them — so the drain lemmas are
re-derived while every other phase (R5 spread, `(d,e)` drain, `cround`,
bootstraps) ports verbatim.

Author: Claude
Tokens used: 60136
-/

namespace Sz23_694_unofficial_646

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase 1: rule R5 spreads register `a` into `d` (`+1` each) and `e` (`+2` each). -/
theorem phase1 : ∀ e c d, (⟨e, 0, 0, c, d⟩ : Q) [fm]⊢* ⟨0, 0, 0, c + e, d + 2*e⟩ := by
  intro e; induction e with
  | zero => intro c d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+2))
    rw [show (c+1)+e = c+(e+1) from by ring, show (d+2)+2*e = d+2*(e+1) from by ring]; finish

/-- One drain round (R6,R1,R2,R2) removes `1` from `d` and `3` from `e`. -/
theorem round2 (C D : ℕ) : (⟨0, 0, 0, C+1, D+3⟩ : Q) [fm]⊢* ⟨0, 0, 0, C, D⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Repeated drain rounds bring `d` and `e` down together. -/
theorem round2_chain : ∀ m C D, (⟨0, 0, 0, C+m, D+3*m⟩ : Q) [fm]⊢* ⟨0, 0, 0, C, D⟩ := by
  intro m; induction m with
  | zero => intro C D; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ m ih =>
    intro C D
    rw [show C+(m+1) = (C+m)+1 from by ring, show D+3*(m+1) = (D+3*m)+3 from by ring]
    apply stepStar_trans (round2 (C+m) (D+3*m))
    exact ih C D

/-- Rule R4 (`b → 2c`) converts all of register `b` into register `c` (each unit of
`b` adds `2` to `c`); with `d = e = 0` it has priority over the `c → a` rule. -/
theorem bToC : ∀ b A C, (⟨A, b, C, 0, 0⟩ : Q) [fm]⊢* ⟨A, 0, C + 2*b, 0, 0⟩ := by
  intro b; induction b with
  | zero => intro A C; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ b ih =>
    intro A C
    step fm
    apply stepStar_trans (ih A (C+2))
    rw [show (C+2)+2*b = C+2*(b+1) from by ring]; finish

/-- Rule R3 (`c → a`) drains all of register `c` into register `a` (with `b = 0`). -/
theorem cToA : ∀ C A, (⟨A, 0, C, 0, 0⟩ : Q) [fm]⊢* ⟨A + C, 0, 0, 0, 0⟩ := by
  intro C; induction C with
  | zero => intro A; simp only [Nat.add_zero]; finish
  | succ C ih =>
    intro A
    step fm
    apply stepStar_trans (ih (A+1))
    rw [show (A+1)+C = A+(C+1) from by ring]; finish

/-- Drain registers `c` and `b` fully into `a`: each unit of `b` contributes `2`.
In #646 the `b → 2c` rule fires first, so `b` is entirely turned into `c` before
`c` drains into `a`; the net effect matches #645. -/
theorem drain_full : ∀ b a e, (⟨e, b, a, 0, 0⟩ : Q) [fm]⊢* ⟨e + a + 2*b, 0, 0, 0, 0⟩ := by
  intro b a e
  apply stepStar_trans (bToC b e a)
  have h := cToA (a + 2*b) e
  rw [show e + (a+2*b) = e + a + 2*b from by ring] at h; exact h

/-- One d-drain round (R1,R1,R4) removes `2` from `d` and adds `3` to `b`. -/
theorem cround (B C : ℕ) : (⟨0, B, 2, C+2, 0⟩ : Q) [fm]⊢* ⟨0, B+3, 2, C, 0⟩ := by
  step fm; step fm; step fm; finish

/-- Drain register `d` (with `c = 2`) fully into `a`, ending all-but-`a` at zero. -/
theorem fulldrain : ∀ c B, (⟨0, B, 2, c, 0⟩ : Q) [fm]⊢* ⟨2 + 2*B + 3*c, 0, 0, 0, 0⟩ := by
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

/-- Canonical step from `a = 3k+1`: increases `a` by 1. -/
theorem transA (k : ℕ) : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+2, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*k+1, 6*k+2⟩ := by
    have h := phase1 (3*k+1) 0 0
    rw [show (0:ℕ)+(3*k+1) = 3*k+1 from by ring, show (0:ℕ)+2*(3*k+1) = 6*k+2 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 0, 3*k+1, 6*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 0, k+1, 2⟩ := by
    have h := round2_chain (2*k) (k+1) 2
    rw [show (k+1)+2*k = 3*k+1 from by ring, show 2+3*(2*k) = 6*k+2 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 0, k+1, 2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, k, 0⟩ := by
    execute fm 4
  have p4 : (⟨0, 0, 2, k, 0⟩ : Q) [fm]⊢* ⟨3*k+2, 0, 0, 0, 0⟩ := by
    have h := fulldrain k 0
    rw [show 2+2*0+3*k = 3*k+2 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Canonical step from `a = 3k+2`: increases `a` by 2. -/
theorem transB (k : ℕ) : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+4, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*k+2, 6*k+4⟩ := by
    have h := phase1 (3*k+2) 0 0
    rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring, show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 0, 3*k+2, 6*k+4⟩ : Q) [fm]⊢* ⟨0, 0, 0, k+1, 1⟩ := by
    have h := round2_chain (2*k+1) (k+1) 1
    rw [show (k+1)+(2*k+1) = 3*k+2 from by ring, show 1+3*(2*k+1) = 6*k+4 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 0, k+1, 1⟩ : Q) [fm]⊢⁺ ⟨0, 1, 2, k, 0⟩ := by
    execute fm 3
  have p4 : (⟨0, 1, 2, k, 0⟩ : Q) [fm]⊢* ⟨3*k+4, 0, 0, 0, 0⟩ := by
    have h := fulldrain k 1
    rw [show 2+2*1+3*k = 3*k+4 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Two canonical steps map the canonical family `a = 3k+1` to `a = 3(k+1)+1`. -/
theorem main_trans (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(k+1)+1, 0, 0, 0, 0⟩ := by
  rw [show 3*(k+1)+1 = 3*k+4 from by ring]
  exact stepPlus_trans (transA k) (transB k)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨3*k+1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩

end Sz23_694_unofficial_646
