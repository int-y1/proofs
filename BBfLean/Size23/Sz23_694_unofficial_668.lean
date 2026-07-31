import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #668: [9/35, 2/5, 1/33, 25/3, 847/2, 5/11]

Vector representation:
```
 0  2 -1 -1  0
 1  0 -1  0  0
 0 -1  0  0 -1
 0 -1  2  0  0
-1  0  0  1  2
 0  0  1  0 -1
```

This Fractran program doesn't halt.

This machine is the register-relabel `σ` of the proven #663 that swaps registers
`a` and `e` (positions 1 and 5); the rule order is identical, and one checks
`fm₆₆₈ ∘ σ = σ ∘ fm₆₆₃` as total functions, so the whole proof ports verbatim
under `σ`. The canonical states are `(a, 0, 0, 0, 0)` whose `a` value runs through
`1, 2, 4, 5, 7, 8, ...` (skipping multiples of 3). Each macro first spreads `a`
into `(d, e) = (a, 2a)` via rule R5, drains the pair with rounds that remove
`(3, 1)` from `(e, d)`, then funnels the residue through registers `b, c` back
into `a`. The quantity `2b + c + 3d + e + a` is conserved through the final drain,
fixing the output. From `a = 3k+1` the machine reaches `a = 3k+2`, and from
`a = 3k+2` it reaches `a = 3(k+1)+1`, so `a` grows without bound and the program
never halts. The starting state `c₀ = (1,0,0,0,0)` is already the first canonical
state (`k = 0`), so no bootstrap steps are needed.

Author: Claude
Tokens used: 62814
-/

namespace Sz23_694_unofficial_668

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase 1: rule R5 spreads register `a` into `e` (`+2` each) and `d` (`+1` each). -/
theorem phase1 : ∀ e c d, (⟨e, 0, 0, c, d⟩ : Q) [fm]⊢* ⟨0, 0, 0, c + e, d + 2*e⟩ := by
  intro e; induction e with
  | zero => intro c d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+2))
    rw [show (c+1)+e = c+(e+1) from by ring, show (d+2)+2*e = d+2*(e+1) from by ring]; finish

/-- One drain round (R6,R1,R3,R3) removes `3` from `e` and `1` from `d`. -/
theorem round2 (C D : ℕ) : (⟨0, 0, 0, C+1, D+3⟩ : Q) [fm]⊢* ⟨0, 0, 0, C, D⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Repeated drain rounds bring `e` and `d` down together. -/
theorem round2_chain : ∀ m C D, (⟨0, 0, 0, C+m, D+3*m⟩ : Q) [fm]⊢* ⟨0, 0, 0, C, D⟩ := by
  intro m; induction m with
  | zero => intro C D; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ m ih =>
    intro C D
    rw [show C+(m+1) = (C+m)+1 from by ring, show D+3*(m+1) = (D+3*m)+3 from by ring]
    apply stepStar_trans (round2 (C+m) (D+3*m))
    exact ih C D

/-- Rule R2 drains register `c` into register `a`, keeping register `b` untouched. -/
theorem c_drain : ∀ c b e, (⟨e, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨e+c, b, 0, 0, 0⟩ := by
  intro c; induction c with
  | zero => intro b e; simp only [Nat.add_zero]; finish
  | succ c ih =>
    intro b e
    step fm
    apply stepStar_trans (ih b (e+1))
    rw [show (e+1)+c = e+(c+1) from by ring]; finish

/-- Terminal funnel (`d = 0`): drain `c` into `a` first, then refill `c` from `b`
via rule R4. Result `(e,b,c,0,0) ⊢* (e+c+2b,0,0,0,0)`. -/
theorem bc_drain : ∀ b c e, (⟨e, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨e + c + 2*b, 0, 0, 0, 0⟩ := by
  intro b; induction b with
  | zero =>
    intro c e
    have h := c_drain c 0 e
    rw [show e + c + 2*0 = e + c from by ring]; exact h
  | succ b ih =>
    intro c e
    apply stepStar_trans (c_drain c (b+1) e)
    step fm
    apply stepStar_trans (ih 2 (e+c))
    rw [show (e+c) + 2 + 2*b = e + c + 2*(b+1) from by ring]; finish

/-- The full drain: `2b + c + 3d + e` is conserved, so `(e,b,c,d,0)` drains to
`(2b+c+3d+e,0,0,0,0)` whenever it does not stall at the dead state `(0,0,0,d,0)`. -/
theorem draind : ∀ d N b c, (0 < b ∨ 0 < c) → N = 2*b + c + 3*d →
    (⟨0, b, c, d, 0⟩ : Q) [fm]⊢* ⟨N, 0, 0, 0, 0⟩ := by
  intro d; induction d with
  | zero =>
    intro N b c _ hN
    have h := bc_drain b c 0
    rw [show N = 0 + c + 2*b from by omega]; exact h
  | succ d ih =>
    intro N b c hbc hN
    rcases c with _ | c'
    · have hb : 0 < b := by rcases hbc with h | h; exact h; omega
      obtain ⟨b', rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
      step fm; step fm
      exact ih N (b'+2) 1 (Or.inl (by omega)) (by omega)
    · step fm
      exact ih N (b+2) c' (Or.inl (by omega)) (by omega)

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
    exact draind k (3*k+2) 0 2 (Or.inr (by omega)) (by ring)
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
    exact draind k (3*k+4) 1 2 (Or.inl (by omega)) (by ring)
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Two canonical steps map the canonical family `a = 3k+1` to `a = 3(k+1)+1`. -/
theorem main_trans (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(k+1)+1, 0, 0, 0, 0⟩ := by
  rw [show 3*(k+1)+1 = 3*k+4 from by ring]
  exact stepPlus_trans (transA k) (transB k)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨1, 0, 0, 0, 0⟩) (by finish)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨3*k+1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩
