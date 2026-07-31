import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #415: [5/6, 7/3, 99/35, 2/11, 5/7, 15/2]

Vector representation:
```
-1 -1  1  0  0
 0 -1  0  1  0
 0  2 -1 -1  1
 1  0  0  0 -1
 0  0  1 -1  0
-1  1  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the reachable orbit passes through the canonical
family `(0,0,0,d,e)` with `d` a power of two: parameterizing `d = 2m+2` and
`e = 2m+1+f` (so `0 ≤ f ≤ 2m+1`), one macro step maps the state as follows.  First
`R4` drains `e` into `a` giving `(2m+1+f,0,0,2m+2,0)`, then `R5` opens a `c`, and a
long interleaved sweep (`R3,R1,R1` while `a ≥ 2`, then `R3,R2,R2` once `a = 0`)
carries the register mass back into `d` and `e`:

* `(0,0,0,2m+2,2m+1+f) ⊢⁺ (0,0,0,2m+2,2m+2+f)` when `f ≤ 2m` (`e` increments), and
* `(0,0,0,2m+2,4m+2) ⊢⁺ (0,0,0,4m+4,4m+3)` when `f = 2m+1` (`d` doubles, after an
  extra `R4` refill, an `R6,R1` sweep, and a final `R3,R2,R2` drain).

Both branches keep the state inside the family, so from the bootstrap state
`(0,0,0,2,1)` the machine runs forever: `d` runs through the powers of two while `e`
counts, and the state never reaches an all-zero (halting) configuration.

Author: Claude
Tokens used: 144719
-/

namespace Sz23_694_unofficial_415

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-! ## Robust single-step lemmas -/

theorem sR1 : (⟨a+1,b+1,c,d,e⟩ : Q) [fm]⊢ ⟨a,b,c+1,d,e⟩ := rfl
theorem sR2 : (⟨0,b+1,c,d,e⟩ : Q) [fm]⊢ ⟨0,b,c,d+1,e⟩ := rfl
theorem sR3 : (⟨a,0,c+1,d+1,e⟩ : Q) [fm]⊢ ⟨a,2,c,d,e+1⟩ := by rcases a with _|a <;> rfl
theorem sR4c0 : (⟨a,0,0,d,e+1⟩ : Q) [fm]⊢ ⟨a+1,0,0,d,e⟩ := by
  rcases a with _|a <;> rcases d with _|d <;> rfl
theorem sR4d0 : (⟨a,0,c,0,e+1⟩ : Q) [fm]⊢ ⟨a+1,0,c,0,e⟩ := by
  rcases a with _|a <;> rcases c with _|c <;> rfl
theorem sR5 : (⟨a,0,0,d+1,0⟩ : Q) [fm]⊢ ⟨a,0,1,d,0⟩ := by
  rcases a with _|a <;> rcases d with _|d <;> rfl
theorem sR6 : (⟨a+1,0,c,0,0⟩ : Q) [fm]⊢ ⟨a,1,c+1,0,0⟩ := by rcases c with _|c <;> rfl

/-! ## Phase lemmas -/

/-- `R3,R1,R1` sub-round: while `a ≥ 2`, moves `a` (in pairs) and `d` into `c` and `e`. -/
theorem L1 : ∀ j a c d e, (⟨a+2*j, 0, c+1, d+j, e⟩ : Q) [fm]⊢* ⟨a, 0, c+1+j, d, e+j⟩ := by
  intro j
  induction j with
  | zero => intro a c d e; finish
  | succ j ih =>
    intro a c d e
    rw [show a+2*(j+1) = (a+2*j)+2 from by ring, show d+(j+1) = (d+j)+1 from by ring,
        show c+1+(j+1) = (c+1)+1+j from by ring, show e+(j+1) = (e+1)+j from by ring]
    apply stepStar_trans (step_stepStar (sR3 (a := (a+2*j)+2) (c := c) (d := d+j) (e := e)))
    apply stepStar_trans (step_stepStar (sR1 (a := (a+2*j)+1) (b := 1) (c := c) (d := d+j) (e := e+1)))
    apply stepStar_trans (step_stepStar (sR1 (a := a+2*j) (b := 0) (c := c+1) (d := d+j) (e := e+1)))
    exact ih a (c+1) d (e+1)

/-- `R3,R2,R2` sub-round: while `a = 0`, drains `c` into `d` and `e`. -/
theorem L2 : ∀ n c d e, (⟨0, 0, c+n, d+1, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d+1+n, e+n⟩ := by
  intro n
  induction n with
  | zero => intro c d e; finish
  | succ n ih =>
    intro c d e
    rw [show c+(n+1) = (c+n)+1 from by ring, show d+1+(n+1) = (d+1)+1+n from by ring,
        show e+(n+1) = (e+1)+n from by ring]
    apply stepStar_trans (step_stepStar (sR3 (a := 0) (c := c+n) (d := d) (e := e)))
    apply stepStar_trans (step_stepStar (sR2 (b := 1) (c := c+n) (d := d) (e := e+1)))
    apply stepStar_trans (step_stepStar (sR2 (b := 0) (c := c+n) (d := d+1) (e := e+1)))
    exact ih c (d+1) (e+1)

/-- `a = 1` fixup: `R3,R1,R2` closes out the last unit of `a`. -/
theorem Lfix : ∀ c d e, (⟨1, 0, c+1, d+1, e⟩ : Q) [fm]⊢* ⟨0, 0, c+1, d+1, e+1⟩ := by
  intro c d e
  apply stepStar_trans (step_stepStar (sR3 (a := 1) (c := c) (d := d) (e := e)))
  apply stepStar_trans (step_stepStar (sR1 (a := 0) (b := 1) (c := c) (d := d) (e := e+1)))
  apply stepStar_trans (step_stepStar (sR2 (b := 0) (c := c+1) (d := d) (e := e+1)))
  finish

/-- `R4` drain (with `c = 0`): moves `e` into `a`. -/
theorem LR4c0 : ∀ k a d e, (⟨a, 0, 0, d, e+k⟩ : Q) [fm]⊢* ⟨a+k, 0, 0, d, e⟩ := by
  intro k
  induction k with
  | zero => intro a d e; finish
  | succ k ih =>
    intro a d e
    rw [show e+(k+1) = (e+k)+1 from by ring, show a+(k+1) = (a+1)+k from by ring]
    apply stepStar_trans (step_stepStar (sR4c0 (a := a) (d := d) (e := e+k)))
    exact ih (a+1) d e

/-- `R4` drain (with `d = 0`): moves `e` into `a`. -/
theorem LR4d0 : ∀ k a c e, (⟨a, 0, c, 0, e+k⟩ : Q) [fm]⊢* ⟨a+k, 0, c, 0, e⟩ := by
  intro k
  induction k with
  | zero => intro a c e; finish
  | succ k ih =>
    intro a c e
    rw [show e+(k+1) = (e+k)+1 from by ring, show a+(k+1) = (a+1)+k from by ring]
    apply stepStar_trans (step_stepStar (sR4d0 (a := a) (c := c) (e := e+k)))
    exact ih (a+1) c e

/-- `R6,R1` sweep (with `d = e = 0`): moves `a` (in pairs) into `c`. -/
theorem LR6R1 : ∀ k a c, (⟨a+2*k, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c+2*k, 0, 0⟩ := by
  intro k
  induction k with
  | zero => intro a c; finish
  | succ k ih =>
    intro a c
    rw [show a+2*(k+1) = (a+2*k)+2 from by ring, show c+2*(k+1) = (c+2)+2*k from by ring]
    apply stepStar_trans (step_stepStar (sR6 (a := (a+2*k)+1) (c := c)))
    apply stepStar_trans (step_stepStar (sR1 (a := a+2*k) (b := 0) (c := c+1) (d := 0) (e := 0)))
    rw [show (c+1)+1 = c+2 from by ring]
    exact ih a (c+2)

/-- `R6,R2` fixup: last unit of `a` opens a fresh `d`. -/
theorem LR6R2fix : ∀ c, (⟨1, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+1, 1, 0⟩ := by
  intro c
  apply stepStar_trans (step_stepStar (sR6 (a := 0) (c := c)))
  apply stepStar_trans (step_stepStar (sR2 (b := 0) (c := c+1) (d := 0) (e := 0)))
  finish

/-- `R4` phase: drains a full `e` register into `a` (`e ≥ 1`). -/
theorem phaseA : ∀ k a d, (⟨a, 0, 0, d, k+1⟩ : Q) [fm]⊢⁺ ⟨a+k+1, 0, 0, d, 0⟩ := by
  intro k a d
  refine step_stepStar_stepPlus (sR4c0 (a := a) (d := d) (e := k)) ?_
  have h := LR4c0 k (a+1) d 0
  simp only [Nat.zero_add] at h
  rw [show (a+1)+k = a+k+1 from by ring] at h
  exact h

/-! ## Non-doubling middle sweep -/

/-- After phase `A`/`R5` the state is `(A,0,1,D,0)`; when `A+1 ≤ 2D` the interleaved
    sweep lands back on the canonical state `(0,0,0,D+1,A+1)`. -/
theorem midN : ∀ D A, A + 1 ≤ 2*D → (⟨A, 0, 1, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, A+1⟩ := by
  intro D A hDA
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' A
  · -- `A = 2*j`
    obtain ⟨g, rfl⟩ : ∃ g, D = j+1+g := ⟨D-(j+1), by omega⟩
    have hA : (⟨2*j,0,1,j+1+g,0⟩ : Q) [fm]⊢* ⟨0,0,1+j,1+g,j⟩ := by
      have h := L1 j 0 0 (1+g) 0
      simp only [Nat.zero_add] at h
      rwa [show 1+g+j = j+1+g from by ring] at h
    have hB : (⟨0,0,1+j,1+g,j⟩ : Q) [fm]⊢* ⟨0,0,0,(j+1+g)+1,2*j+1⟩ := by
      have h := L2 (1+j) 0 g j
      simp only [Nat.zero_add] at h
      rw [show g+1+(1+j) = (j+1+g)+1 from by ring, show j+(1+j) = 2*j+1 from by ring,
          show g+1 = 1+g from by ring] at h
      exact h
    exact stepStar_trans hA hB
  · -- `A = 2*j+1`
    obtain ⟨g, rfl⟩ : ∃ g, D = j+1+g := ⟨D-(j+1), by omega⟩
    have hA : (⟨2*j+1,0,1,j+1+g,0⟩ : Q) [fm]⊢* ⟨1,0,j+1,g+1,j⟩ := by
      have h := L1 j 1 0 (1+g) 0
      simp only [Nat.zero_add] at h
      rw [show 1+2*j = 2*j+1 from by ring, show 1+g+j = j+1+g from by ring,
          show 1+j = j+1 from by ring, show 1+g = g+1 from by ring] at h
      exact h
    have hFix := Lfix j g j
    have hB : (⟨0,0,j+1,g+1,j+1⟩ : Q) [fm]⊢* ⟨0,0,0,(j+1+g)+1,(2*j+1)+1⟩ := by
      have h := L2 (j+1) 0 g (j+1)
      simp only [Nat.zero_add] at h
      rw [show g+1+(j+1) = (j+1+g)+1 from by ring, show (j+1)+(j+1) = (2*j+1)+1 from by ring] at h
      exact h
    exact stepStar_trans hA (stepStar_trans hFix hB)

/-! ## Macro transitions -/

/-- Non-doubling macro: `e` increments by one. -/
theorem macroN : ∀ m f, f ≤ 2*m →
    (⟨0,0,0,2*m+2,2*m+1+f⟩ : Q) [fm]⊢⁺ ⟨0,0,0,2*m+2,2*m+2+f⟩ := by
  intro m f hf
  have hA : (⟨0,0,0,2*m+2,2*m+1+f⟩ : Q) [fm]⊢⁺ ⟨2*m+1+f,0,0,2*m+2,0⟩ := by
    have h := phaseA (2*m+f) 0 (2*m+2)
    rw [show (2*m+f)+1 = 2*m+1+f from by ring, show 0+(2*m+f)+1 = 2*m+1+f from by ring] at h
    exact h
  have hB : (⟨2*m+1+f,0,0,2*m+2,0⟩ : Q) [fm]⊢ ⟨2*m+1+f,0,1,2*m+1,0⟩ := by
    have h := sR5 (a := 2*m+1+f) (d := 2*m+1)
    rw [show (2*m+1)+1 = 2*m+2 from by ring] at h
    exact h
  have hC : (⟨2*m+1+f,0,1,2*m+1,0⟩ : Q) [fm]⊢* ⟨0,0,0,2*m+2,2*m+2+f⟩ := by
    have h := midN (2*m+1) (2*m+1+f) (by omega)
    rw [show (2*m+1)+1 = 2*m+2 from by ring, show (2*m+1+f)+1 = 2*m+2+f from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus (stepPlus_step_stepPlus hA hB) hC

/-- Doubling macro: `d` doubles when `f = 2m+1`. -/
theorem macroD : ∀ m, (⟨0,0,0,2*m+2,4*m+2⟩ : Q) [fm]⊢⁺ ⟨0,0,0,4*m+4,4*m+3⟩ := by
  intro m
  have hA : (⟨0,0,0,2*m+2,4*m+2⟩ : Q) [fm]⊢⁺ ⟨4*m+2,0,0,2*m+2,0⟩ := by
    have h := phaseA (4*m+1) 0 (2*m+2)
    rw [show (4*m+1)+1 = 4*m+2 from by ring, show 0+(4*m+1)+1 = 4*m+2 from by ring] at h
    exact h
  have hB : (⟨4*m+2,0,0,2*m+2,0⟩ : Q) [fm]⊢ ⟨4*m+2,0,1,2*m+1,0⟩ := by
    have h := sR5 (a := 4*m+2) (d := 2*m+1)
    rw [show (2*m+1)+1 = 2*m+2 from by ring] at h
    exact h
  have hC : (⟨4*m+2,0,1,2*m+1,0⟩ : Q) [fm]⊢* ⟨0,0,2*m+2,0,2*m+1⟩ := by
    have h := L1 (2*m+1) 0 0 0 0
    simp only [Nat.zero_add] at h
    rw [show 2*(2*m+1) = 4*m+2 from by ring, show 1+(2*m+1) = 2*m+2 from by ring] at h
    exact h
  have hD : (⟨0,0,2*m+2,0,2*m+1⟩ : Q) [fm]⊢* ⟨2*m+1,0,2*m+2,0,0⟩ := by
    have h := LR4d0 (2*m+1) 0 (2*m+2) 0
    simp only [Nat.zero_add] at h
    exact h
  have hE : (⟨2*m+1,0,2*m+2,0,0⟩ : Q) [fm]⊢* ⟨1,0,4*m+2,0,0⟩ := by
    have h := LR6R1 m 1 (2*m+2)
    rw [show 1+2*m = 2*m+1 from by ring, show (2*m+2)+2*m = 4*m+2 from by ring] at h
    exact h
  have hF : (⟨1,0,4*m+2,0,0⟩ : Q) [fm]⊢* ⟨0,0,4*m+3,1,0⟩ := by
    have h := LR6R2fix (4*m+2)
    rw [show (4*m+2)+1 = 4*m+3 from by ring] at h
    exact h
  have hG : (⟨0,0,4*m+3,1,0⟩ : Q) [fm]⊢* ⟨0,0,0,4*m+4,4*m+3⟩ := by
    have h := L2 (4*m+3) 0 0 0
    simp only [Nat.zero_add] at h
    rw [show 1+(4*m+3) = 4*m+4 from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus (stepPlus_step_stepPlus hA hB)
    (stepStar_trans hC (stepStar_trans hD (stepStar_trans hE (stepStar_trans hF hG))))

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,0,0,2,1⟩) (by execute fm 5)
  apply progress_nonhalt (P := fun q => ∃ m f, f ≤ 2*m+1 ∧ q = ⟨0,0,0,2*m+2,2*m+1+f⟩)
  · rintro q ⟨m, f, hf, rfl⟩
    rcases Nat.lt_or_ge f (2*m+1) with h | h
    · refine ⟨⟨0,0,0,2*m+2,2*m+2+f⟩, ⟨m, f+1, by omega, ?_⟩, ?_⟩
      · simp only [Q, Prod.mk.injEq, true_and]; omega
      · exact macroN m f (by omega)
    · have hfe : f = 2*m+1 := by omega
      subst hfe
      refine ⟨⟨0,0,0,4*m+4,4*m+3⟩, ⟨2*m+1, 0, by omega, ?_⟩, ?_⟩
      · simp only [Q, Prod.mk.injEq, true_and]; omega
      · have hlhs : (⟨0,0,0,2*m+2,2*m+1+(2*m+1)⟩ : Q) = ⟨0,0,0,2*m+2,4*m+2⟩ := by
          simp only [Prod.mk.injEq, true_and]; omega
        rw [hlhs]; exact macroD m
  · exact ⟨0, 0, by omega, rfl⟩

end Sz23_694_unofficial_415
