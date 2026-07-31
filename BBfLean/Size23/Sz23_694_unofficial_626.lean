import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #626: [9/10, 5/21, 4/3, 539/2, 9/77]

Vector representation:
```
-1  2 -1  0  0
 0 -1  1 -1  0
 2 -1  0  0  0
-1  0  0  2  1
 0  2  0 -1 -1
```

This Fractran program doesn't halt.

This machine is the register-relabel `(a,b,c,d,e) ↦ (c,a,b,d,e)` of the proven
non-halting machine #331 (same rule priority), so the two `fm` maps are conjugate as
total functions. The reachable orbit funnels into canonical states `(c,0,0,0,e)` with
`c ≡ 1` or `2 (mod 3)`. From such a state the machine pumps `c` (register `a`) into `d`
(`R4`, giving `(0,0,0,2c,e+c)`), then drains `d` back down via `R5,R2,R2` rounds
(`d -= 3`, `b += 2`, `e -= 1` per round) with a short `d ∈ {1,2}` residue tail, and finally
converts `b` (and the residual `a`) into a fresh `c` through `R3,R1,R1` rounds that conserve
`3b+c` and the residual. The two canonical-to-canonical macros are
`(3m+1,0,0,0,e) ⊢⁺ (3(4m+1)+2,0,0,0,e+m)` and `(3m+2,0,0,0,e) ⊢⁺ (3(4m+3)+1,0,0,0,e+m)`,
so `c` follows the autonomous odometer `c ↦ 4c+1` (when `c ≡ 1`) or `c ↦ 4c+2` (when
`c ≡ 2`); the residue alternates `1,2,1,2,…` and never reaches `0`, so `c` grows without
bound and the machine never halts.

Author: Claude
Tokens used: 59913
-/

namespace Sz23_694_unofficial_626

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-! ### Atomic step lemmas (each generic over its symbolic registers). -/

/-- `R4`: pump one unit of `c` (register `a`) into `d` (fires when the others are `0`). -/
theorem r4step : ∀ c dd ee, (⟨c+1, 0, 0, dd, ee⟩ : Q) [fm]⊢ ⟨c, 0, 0, dd+2, ee+1⟩ := by
  intro c dd ee; rcases dd with _ | dd <;> rcases ee with _ | ee <;> rfl

/-- `R5`: `d,e -= 1`, `b += 2`. -/
theorem r5step : ∀ b dd ee, (⟨0, 0, b, dd+1, ee+1⟩ : Q) [fm]⊢ ⟨0, 2, b, dd, ee⟩ := by
  intro b dd ee; rcases b with _ | b <;> rfl

/-- `R2`: `b,d -= 1`, `c += 1`. -/
theorem r2step : ∀ A b dd ee, (⟨0, A+1, b, dd+1, ee⟩ : Q) [fm]⊢ ⟨0, A, b+1, dd, ee⟩ := by
  intro A b dd ee; rcases b with _ | b <;> rfl

/-- `R3` variant used when the `c` slot is `0`: `b -= 1`, `a += 2`. -/
theorem r3a : ∀ a b ee, (⟨0, a+1, b, 0, ee⟩ : Q) [fm]⊢ ⟨2, a, b, 0, ee⟩ := by
  intro a b ee; rcases b with _ | b <;> rfl

/-- `R3` variant used when the `b` slot residual is `0`. -/
theorem r3b : ∀ a c ee, (⟨c, a+1, 0, 0, ee⟩ : Q) [fm]⊢ ⟨c+2, a, 0, 0, ee⟩ := by
  intro a c ee; rcases c with _ | c <;> rfl

/-- `R1`: `a,c -= 1`, `b += 2`. -/
theorem r1step : ∀ a b c ee, (⟨c+1, a, b+1, 0, ee⟩ : Q) [fm]⊢ ⟨c, a+2, b, 0, ee⟩ := by
  intro a b c ee; rcases a with _ | a <;> rfl

/-! ### Phase A: pump `c` (register `a`) into `d`. -/

theorem buildA : ∀ n dd ee, (⟨n, 0, 0, dd, ee⟩ : Q) [fm]⊢* ⟨0, 0, 0, dd+2*n, ee+n⟩ := by
  intro n; induction n with
  | zero => intro dd ee; rw [show dd+2*0 = dd from by ring, show ee+0 = ee from by ring]; finish
  | succ n ih =>
    intro dd ee
    apply stepStar_trans (step_stepStar (r4step n dd ee))
    have h := ih (dd+2) (ee+1)
    rw [show (dd+2)+2*n = dd+2*(n+1) from by ring, show (ee+1)+n = ee+(n+1) from by ring] at h
    exact h

/-! ### Phase B: drain `d` via `R5,R2,R2` rounds. -/

/-- One drain round: `d -= 3`, `c += 2`, `e -= 1`. -/
theorem roundB : ∀ b dd ee, (⟨0, 0, b, dd+3, ee+1⟩ : Q) [fm]⊢* ⟨0, 0, b+2, dd, ee⟩ := by
  intro b dd ee
  apply stepStar_trans (step_stepStar (r5step b (dd+2) ee))
  apply stepStar_trans (step_stepStar (r2step 1 b (dd+1) ee))
  exact step_stepStar (r2step 0 (b+1) dd ee)

theorem drainB : ∀ k b dd ee, (⟨0, 0, b, dd+3*k, ee+k⟩ : Q) [fm]⊢* ⟨0, 0, b+2*k, dd, ee⟩ := by
  intro k; induction k with
  | zero =>
    intro b dd ee
    rw [show dd+3*0 = dd from by ring, show ee+0 = ee from by ring, show b+2*0 = b from by ring]
    finish
  | succ k ih =>
    intro b dd ee
    rw [show dd+3*(k+1) = (dd+3*k)+3 from by ring, show ee+(k+1) = (ee+k)+1 from by ring]
    apply stepStar_trans (roundB b (dd+3*k) (ee+k))
    have h := ih (b+2) dd ee
    rw [show (b+2)+2*k = b+2*(k+1) from by ring] at h
    exact h

/-! ### Phase C: convert residual `a` and `b` into `c`, conserving the residual. -/

/-- Drain the residual `a` into `c`. -/
theorem tail0 : ∀ n c ee, (⟨c, n, 0, 0, ee⟩ : Q) [fm]⊢* ⟨c+2*n, 0, 0, 0, ee⟩ := by
  intro n; induction n with
  | zero => intro c ee; rw [show c+2*0 = c from by ring]; finish
  | succ n ih =>
    intro c ee
    apply stepStar_trans (step_stepStar (r3b n c ee))
    have h := ih (c+2) ee
    rw [show (c+2)+2*n = c+2*(n+1) from by ring] at h
    exact h

/-- One `R3,R1,R1` round: moves `2` off the `b` slot and adds `3` to `a`. -/
theorem roundC : ∀ a b ee, (⟨0, a+1, b+2, 0, ee⟩ : Q) [fm]⊢* ⟨0, (a+3)+1, b, 0, ee⟩ := by
  intro a b ee
  apply stepStar_trans (step_stepStar (r3a a (b+2) ee))
  apply stepStar_trans (step_stepStar (r1step a (b+1) 1 ee))
  exact step_stepStar (r1step (a+2) b 0 ee)

theorem phaseC : ∀ b a ee, (⟨0, a+1, b, 0, ee⟩ : Q) [fm]⊢* ⟨2*(a+1)+3*b, 0, 0, 0, ee⟩ := by
  intro b
  induction' b using Nat.strongRecOn with b IH
  intro a ee
  rcases b with _ | _ | b
  · rw [show 2*(a+1)+3*0 = 0+2*(a+1) from by ring]; exact tail0 (a+1) 0 ee
  · apply stepStar_trans (step_stepStar (r3a a 1 ee))
    apply stepStar_trans (step_stepStar (r1step a 0 1 ee))
    apply stepStar_trans (step_stepStar (r3b (a+1) 1 ee))
    rw [show 2*(a+1)+3*1 = 3+2*(a+1) from by ring]
    exact tail0 (a+1) 3 ee
  · apply stepStar_trans (roundC a b ee)
    have h := IH b (by omega) (a+3) ee
    rw [show 2*(a+1)+3*(b+1+1) = 2*((a+3)+1)+3*b from by ring]
    exact h

/-! ### Canonical-to-canonical macros. -/

theorem macro1 : ∀ m e, (⟨3*m+1, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨3*(4*m+1)+2, 0, 0, 0, e+m⟩ := by
  intro m e
  have h1 := buildA (3*m+1) 0 e
  rw [show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring, show e+(3*m+1) = e+3*m+1 from by ring] at h1
  have h2 := drainB (2*m) 0 2 (e+m+1)
  rw [show (2:ℕ)+3*(2*m) = 6*m+2 from by ring, show (e+m+1)+2*m = e+3*m+1 from by ring,
      show (0:ℕ)+2*(2*m) = 4*m from by ring] at h2
  have h3 := r5step (4*m) 1 (e+m)
  have h4 := r2step 1 (4*m) 0 (e+m)
  have h5 := phaseC (4*m+1) 0 (e+m)
  rw [show 2*(0+1)+3*(4*m+1) = 3*(4*m+1)+2 from by ring] at h5
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2)
    (stepPlus_stepStar_stepPlus (step_stepPlus h3)
      (stepStar_trans (step_stepStar h4) h5))

theorem macro2 : ∀ m e, (⟨3*m+2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨3*(4*m+3)+1, 0, 0, 0, e+m⟩ := by
  intro m e
  have h1 := buildA (3*m+2) 0 e
  rw [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring, show e+(3*m+2) = e+3*m+2 from by ring] at h1
  have h2 := drainB (2*m+1) 0 1 (e+m+1)
  rw [show (1:ℕ)+3*(2*m+1) = 6*m+4 from by ring, show (e+m+1)+(2*m+1) = e+3*m+2 from by ring,
      show (0:ℕ)+2*(2*m+1) = 4*m+2 from by ring] at h2
  have h3 := r5step (4*m+2) 0 (e+m)
  have h5 := phaseC (4*m+2) 1 (e+m)
  rw [show 2*(1+1)+3*(4*m+2) = 3*(4*m+3)+1 from by ring] at h5
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2)
    (stepPlus_stepStar_stepPlus (step_stepPlus h3) h5)

/-! ### Non-halting. -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨5, 0, 0, 0, 0⟩ : Q)) (by execute fm 7)
  apply progress_nonhalt (P := fun q ↦
    (∃ m e, q = (⟨3*m+1, 0, 0, 0, e⟩ : Q)) ∨ (∃ m e, q = (⟨3*m+2, 0, 0, 0, e⟩ : Q)))
  · rintro q (⟨m, e, rfl⟩ | ⟨m, e, rfl⟩)
    · exact ⟨_, Or.inr ⟨4*m+1, e+m, rfl⟩, macro1 m e⟩
    · exact ⟨_, Or.inl ⟨4*m+3, e+m, rfl⟩, macro2 m e⟩
  · exact Or.inr ⟨1, 0, rfl⟩

end Sz23_694_unofficial_626
