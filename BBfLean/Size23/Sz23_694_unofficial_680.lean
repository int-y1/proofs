import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #680: [9/70, 4/165, 539/2, 5/7, 3/5]

Vector representation:
```
-1  2 -1 -1  0
 2 -1 -1  0 -1
-1  0  0  2  1
 0  0  1 -1  0
 0  1 -1  0  0
```

This Fractran program doesn't halt. The orbit repeatedly visits the canonical
family `C(E) = (0,0,2E,0,E)` (the linear invariant `b+c+d = 2e` forces `c = 2E`
here). The induced map on `E` is the piecewise-affine base-3 odometer
`E ↦ ⌊5E/3⌋ + 1`: `E = 3k ↦ 5k+1`, `E = 3k+1 ↦ 5k+2`, `E = 3k+2 ↦ 5k+5`
(for `E ≥ 4`). Each macro drains `c` down to `0` through a repeated 7-step
sub-round `(a,0,2e,0,e) ⊢* (a+5,0,2e-6,0,e-3)` that grows `a` by `5/3` of the
consumed `c`, then rebuilds the next `C(E')` via an `R3` a-drain, a batch of
`b`-rounds, and a final `R4` d-to-c transfer. Since `E` strictly increases at
every macro step, the machine never reaches a dead state.

Author: Claude
Tokens used: 126368
-/

namespace Sz23_694_unofficial_680

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+1, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Core sub-round with `a = 2` (rule order R3 R1 R2 R1 R2 R2 R2). -/
theorem subA (e : ℕ) : ((2,0,2*e+6,0,e+3):Q) [fm]⊢* (7,0,2*e,0,e) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Core sub-round with `a ≥ 3` (rule order R3 R1 R1 R2 R2 R2 R2). -/
theorem subB (A e : ℕ) : ((A+3,0,2*e+6,0,e+3):Q) [fm]⊢* (A+8,0,2*e,0,e) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Iterate the `a ≥ 3` sub-round `n` times. -/
theorem drainB : ∀ n A e, ((A+3,0,2*(e+3*n),0,e+3*n):Q) [fm]⊢* (A+3+5*n,0,2*e,0,e) := by
  intro n; induction' n with n ih <;> intro A e
  · simp; finish
  · have h1 : ((A+3,0,2*(e+3*(n+1)),0,e+3*(n+1)):Q) [fm]⊢* (A+8,0,2*(e+3*n),0,e+3*n) := by
      rw [show 2*(e+3*(n+1)) = 2*(e+3*n)+6 from by ring, show e+3*(n+1) = (e+3*n)+3 from by ring]
      exact subB A (e+3*n)
    apply stepStar_trans h1
    rw [show A+8 = (A+5)+3 from by ring]
    have := ih (A+5) e
    rw [show A+5+3+5*n = A+3+5*(n+1) from by ring] at this
    exact this

theorem drain0 (n A : ℕ) : ((A+3,0,2*(3*n),0,3*n):Q) [fm]⊢* (A+3+5*n,0,0,0,0) := by
  have := drainB n A 0; simpa using this
theorem drain1 (n A : ℕ) : ((A+3,0,2*(3*n+1),0,3*n+1):Q) [fm]⊢* (A+3+5*n,0,2,0,1) := by
  have := drainB n A 1; simpa [Nat.add_comm, Nat.add_left_comm] using this
theorem drain2 (n A : ℕ) : ((A+3,0,2*(3*n+2),0,3*n+2):Q) [fm]⊢* (A+3+5*n,0,4,0,2) := by
  have := drainB n A 2; simpa [Nat.add_comm, Nat.add_left_comm] using this

/-- R3 a-drain: transfer `a` into `d` (doubled) and `e`. -/
theorem phase2 : ∀ A B d e, ((A,B,0,d,e):Q) [fm]⊢* (0,B,0,d+2*A,e+A) := by
  intro A; induction' A with A ih <;> intro B d e
  · simp; finish
  · step fm
    have := ih B (d+2) (e+1)
    rw [show d+2+2*A = d+2*(A+1) from by ring, show e+1+A = e+(A+1) from by ring] at this
    exact this
theorem phase2' (A B e : ℕ) : ((A,B,0,0,e):Q) [fm]⊢* (0,B,0,2*A,e+A) := by
  have := phase2 A B 0 e; simpa using this

/-- `b`-rounds (rule order R4 R2 R3 R3 per round). -/
theorem phase3 : ∀ B D e, ((0,B,0,D+1,e+1):Q) [fm]⊢* (0,0,0,D+1+3*B,e+1+B) := by
  intro B; induction' B with B ih <;> intro D e
  · simp; finish
  · step fm; step fm; step fm; step fm
    have := ih (D+3) (e+1)
    rw [show D+3+1+3*B = D+1+3*(B+1) from by ring, show e+1+1+B = e+1+(B+1) from by ring] at this
    exact this

/-- R4 d-to-c transfer. -/
theorem phase4 : ∀ D c e, ((0,0,c,D,e):Q) [fm]⊢* (0,0,c+D,0,e) := by
  intro D; induction' D with D ih <;> intro c e
  · simp; finish
  · step fm
    have := ih (c+1) e
    rw [show c+1+D = c+(D+1) from by ring] at this
    exact this

theorem tail1 (A : ℕ) : ((A+3,0,2,0,1):Q) [fm]⊢* (A,4,0,0,2) := by
  step fm; step fm; step fm; finish
theorem tail2 (A : ℕ) : ((A+3,0,4,0,2):Q) [fm]⊢* (A+4,2,0,0,1) := by
  step fm; step fm; step fm; step fm; step fm; finish

/-- Rebuild the next canonical state from `(A+1, 2*E1, 0, 0, E1)`. -/
theorem backhalf (A E1 : ℕ) :
    ((A+1, 2*E1, 0, 0, E1):Q) [fm]⊢* (0,0,2*((A+1)+3*E1),0,(A+1)+3*E1) := by
  apply stepStar_trans (phase2' (A+1) (2*E1) E1)
  rw [show 2*(A+1) = (2*A+1)+1 from by ring, show E1+(A+1) = (E1+A)+1 from by ring]
  apply stepStar_trans (phase3 (2*E1) (2*A+1) (E1+A))
  rw [show 2*A+1+1+3*(2*E1) = 2*((A+1)+3*E1) from by ring,
      show E1+A+1+2*E1 = (A+1)+3*E1 from by ring]
  have := phase4 (2*((A+1)+3*E1)) 0 ((A+1)+3*E1)
  rw [show 0+2*((A+1)+3*E1) = 2*((A+1)+3*E1) from by ring] at this
  exact this

/-- Macro for `E = 3s+4` (residue class `E ≡ 1 mod 3`): `E ↦ 5s+7`. -/
theorem M0 (s : ℕ) : ((0,0,2*(3*s+4),0,3*s+4):Q) [fm]⊢⁺ (0,0,2*(5*s+7),0,5*s+7) := by
  rw [show 2*(3*s+4) = 6*s+8 from by ring]
  step fm; step fm
  rw [show 6*s+6 = 2*(3*s)+6 from by ring]
  apply stepStar_trans (subA (3*s))
  apply stepStar_trans (drain0 s 4)
  rw [show 4+3+5*s = (5*s+6)+1 from by ring]
  exact backhalf (5*s+6) 0

/-- Macro for `E = 3s+5` (residue class `E ≡ 2 mod 3`): `E ↦ 5s+10`. -/
theorem M1 (s : ℕ) : ((0,0,2*(3*s+5),0,3*s+5):Q) [fm]⊢⁺ (0,0,2*(5*s+10),0,5*s+10) := by
  rw [show 2*(3*s+5) = 6*s+10 from by ring]
  step fm; step fm
  rw [show 6*s+8 = 2*(3*s+1)+6 from by ring, show 3*s+4 = (3*s+1)+3 from by ring]
  apply stepStar_trans (subA (3*s+1))
  apply stepStar_trans (drain1 s 4)
  rw [show 4+3+5*s = (5*s+4)+3 from by ring]
  apply stepStar_trans (tail1 (5*s+4))
  rw [show (5*s+4:ℕ) = (5*s+3)+1 from by ring, show (4:ℕ) = 2*2 from by ring]
  exact backhalf (5*s+3) 2

/-- Macro for `E = 3s+6` (residue class `E ≡ 0 mod 3`): `E ↦ 5s+11`. -/
theorem M2 (s : ℕ) : ((0,0,2*(3*s+6),0,3*s+6):Q) [fm]⊢⁺ (0,0,2*(5*s+11),0,5*s+11) := by
  rw [show 2*(3*s+6) = 6*s+12 from by ring]
  step fm; step fm
  rw [show 6*s+10 = 2*(3*s+2)+6 from by ring, show 3*s+5 = (3*s+2)+3 from by ring]
  apply stepStar_trans (subA (3*s+2))
  apply stepStar_trans (drain2 s 4)
  rw [show 4+3+5*s = (5*s+4)+3 from by ring]
  apply stepStar_trans (tail2 (5*s+4))
  rw [show 5*s+4+4 = (5*s+7)+1 from by ring, show (2:ℕ) = 2*1 from by ring]
  exact backhalf (5*s+7) 1

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,2*4,0,4)) (by execute fm 30)
  apply progress_nonhalt (fm := fm) (P := fun q ↦ ∃ E, 4 ≤ E ∧ q = (0,0,2*E,0,E))
  · rintro q ⟨E, hE, rfl⟩
    obtain ⟨s, rfl | rfl | rfl⟩ : ∃ s, E = 3*s+4 ∨ E = 3*s+5 ∨ E = 3*s+6 :=
      ⟨(E-4)/3, by omega⟩
    · exact ⟨_, ⟨5*s+7, by omega, rfl⟩, M0 s⟩
    · exact ⟨_, ⟨5*s+10, by omega, rfl⟩, M1 s⟩
    · exact ⟨_, ⟨5*s+11, by omega, rfl⟩, M2 s⟩
  · exact ⟨4, by omega, rfl⟩

end Sz23_694_unofficial_680
