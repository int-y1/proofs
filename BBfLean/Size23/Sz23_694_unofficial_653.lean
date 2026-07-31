import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #653: [9/35, 1/6, 25/3, 11/5, 28/11, 5/2]

Vector representation:
```
 0  2 -1 -1  0
-1 -1  0  0  0
 0 -1  2  0  0
 0  0 -1  0  1
 2  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt.

The orbit settles into canonical states `(0, 0, 0, 0, e)` whose `e` value runs
through `1, 2, 4, 5, 7, 8, ...` (skipping multiples of 3). Each macro first
spreads `e` into `(a, d) = (2e, e)` via rule R5, drains the pair with rounds
that remove `(3, 1)` from `(a, d)`, then funnels the residue through registers
`b, c` back into `e`. The quantity `2b + c + 3d + e` is conserved through the
final drain, fixing the output. From `e = 3k+1` the machine reaches `e = 3k+2`,
and from `e = 3k+2` it reaches `e = 3(k+1)+1`, so `e` grows without bound and the
program never halts. This machine has the same fraction multiset as the proven
#652 but with the priority of the `c→e` and `b→c` rules swapped. The canonical
macro table (and the `phase1`/`round2` register-transfer phases) port unchanged,
but the drain phase differs: here register `b` is emptied fully into `c` (via
the higher-priority `b→c` rule) before `c` drains into `e`, so the drain is
re-derived with the conserved quantity `2b + c + 3d`.

Author: Claude
Tokens used: 78678
-/

namespace Sz23_694_unofficial_653

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase 1: rule R5 spreads register `e` into `a` (`+2` each) and `d` (`+1` each). -/
theorem phase1 : ∀ e c d, (⟨ d, 0, 0, c,e⟩ : Q) [fm]⊢* ⟨ d + 2*e, 0, 0, c + e,0⟩ := by
  intro e; induction e with
  | zero => intro c d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+2))
    rw [show (c+1)+e = c+(e+1) from by ring, show (d+2)+2*e = d+2*(e+1) from by ring]; finish

/-- One drain round (R6,R1,R2,R2) removes `3` from `a` and `1` from `d`. -/
theorem round2 (C D : ℕ) : (⟨ D+3, 0, 0, C+1,0⟩ : Q) [fm]⊢* ⟨ D, 0, 0, C,0⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Repeated drain rounds bring `a` and `d` down together. -/
theorem round2_chain : ∀ m C D, (⟨ D+3*m, 0, 0, C+m,0⟩ : Q) [fm]⊢* ⟨ D, 0, 0, C,0⟩ := by
  intro m; induction m with
  | zero => intro C D; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ m ih =>
    intro C D
    rw [show C+(m+1) = (C+m)+1 from by ring, show D+3*(m+1) = (D+3*m)+3 from by ring]
    apply stepStar_trans (round2 (C+m) (D+3*m))
    exact ih C D

/-- Rule R3 empties register `b` into `c` (each unit of `b` contributes `2`). -/
theorem b_to_c : ∀ b c, (⟨ 0, b, c, 0,0⟩ : Q) [fm]⊢* ⟨ 0, 0, c + 2*b, 0,0⟩ := by
  intro b; induction b with
  | zero => intro c; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ b ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c+2))
    rw [show (c+2)+2*b = c+2*(b+1) from by ring]; finish

/-- Rule R4 drains register `c` into register `e`. -/
theorem c_to_e : ∀ c e, (⟨ 0, 0, c, 0,e⟩ : Q) [fm]⊢* ⟨ 0, 0, 0, 0,e+c⟩ := by
  intro c; induction c with
  | zero => intro e; simp only [Nat.add_zero]; finish
  | succ c ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e+1))
    rw [show (e+1)+c = e+(c+1) from by ring]; finish

/-- Empty `b` into `c`, then `c` into `e`: `(0,b,c,0,0) ⊢* (0,0,0,0,2b+c)`. -/
theorem drain_bc (b c : ℕ) : (⟨ 0, b, c, 0,0⟩ : Q) [fm]⊢* ⟨ 0, 0, 0, 0,c + 2*b⟩ := by
  apply stepStar_trans (b_to_c b c)
  have h := c_to_e (c + 2*b) 0
  rw [show (0:ℕ)+(c+2*b) = c+2*b from by ring] at h
  exact h

/-- The full drain: `2b + c + 3d + e` is conserved, so `(0,b,c,d,0)` drains to
`(0,0,0,0,2b+c+3d)` whenever it does not stall at the dead state `(0,0,0,d,0)`. -/
theorem draind : ∀ d N b c, (0 < b ∨ 0 < c) → N = 2*b + c + 3*d →
    (⟨ 0, b, c, d,0⟩ : Q) [fm]⊢* ⟨ 0, 0, 0, 0,N⟩ := by
  intro d; induction d with
  | zero =>
    intro N b c _ hN
    rw [show N = c + 2*b from by omega]
    exact drain_bc b c
  | succ d ih =>
    intro N b c hbc hN
    rcases c with _ | c'
    · have hb : 0 < b := by rcases hbc with h | h; exact h; omega
      obtain ⟨b', rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
      step fm; step fm
      exact ih N (b'+2) 1 (Or.inl (by omega)) (by omega)
    · step fm
      exact ih N (b+2) c' (Or.inl (by omega)) (by omega)

/-- Canonical step from `e = 3k+1`: increases `e` by 1. -/
theorem transA (k : ℕ) : (⟨ 0, 0, 0, 0,3*k+1⟩ : Q) [fm]⊢⁺ ⟨ 0, 0, 0, 0,3*k+2⟩ := by
  have p1 : (⟨ 0, 0, 0, 0,3*k+1⟩ : Q) [fm]⊢* ⟨ 6*k+2, 0, 0, 3*k+1,0⟩ := by
    have h := phase1 (3*k+1) 0 0
    rw [show (0:ℕ)+(3*k+1) = 3*k+1 from by ring, show (0:ℕ)+2*(3*k+1) = 6*k+2 from by ring] at h
    exact h
  have p2 : (⟨ 6*k+2, 0, 0, 3*k+1,0⟩ : Q) [fm]⊢* ⟨ 2, 0, 0, k+1,0⟩ := by
    have h := round2_chain (2*k) (k+1) 2
    rw [show (k+1)+2*k = 3*k+1 from by ring, show 2+3*(2*k) = 6*k+2 from by ring] at h
    exact h
  have p3 : (⟨ 2, 0, 0, k+1,0⟩ : Q) [fm]⊢⁺ ⟨ 0, 0, 2, k,0⟩ := by
    execute fm 4
  have p4 : (⟨ 0, 0, 2, k,0⟩ : Q) [fm]⊢* ⟨ 0, 0, 0, 0,3*k+2⟩ := by
    exact draind k (3*k+2) 0 2 (Or.inr (by omega)) (by ring)
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Canonical step from `e = 3k+2`: increases `e` by 2. -/
theorem transB (k : ℕ) : (⟨ 0, 0, 0, 0,3*k+2⟩ : Q) [fm]⊢⁺ ⟨ 0, 0, 0, 0,3*k+4⟩ := by
  have p1 : (⟨ 0, 0, 0, 0,3*k+2⟩ : Q) [fm]⊢* ⟨ 6*k+4, 0, 0, 3*k+2,0⟩ := by
    have h := phase1 (3*k+2) 0 0
    rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring, show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring] at h
    exact h
  have p2 : (⟨ 6*k+4, 0, 0, 3*k+2,0⟩ : Q) [fm]⊢* ⟨ 1, 0, 0, k+1,0⟩ := by
    have h := round2_chain (2*k+1) (k+1) 1
    rw [show (k+1)+(2*k+1) = 3*k+2 from by ring, show 1+3*(2*k+1) = 6*k+4 from by ring] at h
    exact h
  have p3 : (⟨ 1, 0, 0, k+1,0⟩ : Q) [fm]⊢⁺ ⟨ 0, 1, 2, k,0⟩ := by
    execute fm 3
  have p4 : (⟨ 0, 1, 2, k,0⟩ : Q) [fm]⊢* ⟨ 0, 0, 0, 0,3*k+4⟩ := by
    exact draind k (3*k+4) 1 2 (Or.inl (by omega)) (by ring)
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Two canonical steps map the canonical family `e = 3k+1` to `e = 3(k+1)+1`. -/
theorem main_trans (k : ℕ) :
    (⟨ 0, 0, 0, 0,3*k+1⟩ : Q) [fm]⊢⁺ ⟨ 0, 0, 0, 0,3*(k+1)+1⟩ := by
  rw [show 3*(k+1)+1 = 3*k+4 from by ring]
  exact stepPlus_trans (transA k) (transB k)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 0, 1⟩) (by execute fm 2)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨0, 0, 0, 0, 3*k+1⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩

end Sz23_694_unofficial_653
