import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #691: [99/35, 5/6, 7/3, 2/11, 5/7, 15/2]

Vector representation:
```
 0  2 -1 -1  1
-1 -1  1  0  0
 0 -1  0  1  0
 1  0  0  0 -1
 0  0  1 -1  0
-1  1  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine is the register-relabel `σ = (a e)` (swap the first and last
registers) of the proven machine #201, and `fm₆₉₁ ∘ σ = σ ∘ fm₂₀₁` as total
functions, so the proof ports verbatim with the two coordinates swapped.
Writing states as `(a,b,c,d,e)`, the reachable orbit passes through the
canonical family `(2m+1+f,0,0,2m+2,0)` (the σ-image of #201's `(0,0,0,2m+2,2m+1+f)`)
with `0 ≤ f ≤ 2m+1`.  One macro step maps

* `(2m+1+f,0,0,2m+2,0) ⊢⁺ (2m+2+f,0,0,2m+2,0)` when `f ≤ 2m` (the counter `a`
  increments), and
* `(4m+2,0,0,2m+2,0) ⊢⁺ (4m+3,0,0,4m+4,0)` when `f = 2m+1` (`d` doubles).

Both branches keep the state inside the family, so from the bootstrap state
`(1,0,0,2,0)` the machine runs forever: `d` runs through the powers of two while
`a` counts, and the state never reaches an all-zero (halting) configuration.

Author: Claude
Tokens used: 85947
-/

namespace Sz23_694_unofficial_691

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-! ## Robust single-step lemmas -/

theorem sR1 : (⟨e,b,c+1,d+1,a⟩ : Q) [fm]⊢ ⟨e,b+2,c,d,a+1⟩ := rfl
theorem sR2a : (⟨e+1,b+1,0,d,a⟩ : Q) [fm]⊢ ⟨e,b,1,d,a⟩ := by rcases d with _|d <;> rfl
theorem sR2b : (⟨e+1,b+1,c,0,a⟩ : Q) [fm]⊢ ⟨e,b,c+1,0,a⟩ := by rcases c with _|c <;> rfl
theorem sR3z : (⟨0,b+1,0,d,a⟩ : Q) [fm]⊢ ⟨0,b,0,d+1,a⟩ := by rcases d with _|d <;> rfl
theorem sR3 : (⟨0,b+1,c,0,a⟩ : Q) [fm]⊢ ⟨0,b,c,1,a⟩ := by rcases c with _|c <;> rfl
theorem sR4d : (⟨e,0,0,d,a+1⟩ : Q) [fm]⊢ ⟨e+1,0,0,d,a⟩ := by
  rcases d with _|d <;> rcases e with _|e <;> rfl
theorem sR4c : (⟨e,0,c,0,a+1⟩ : Q) [fm]⊢ ⟨e+1,0,c,0,a⟩ := by
  rcases c with _|c <;> rcases e with _|e <;> rfl
theorem sR5 : (⟨e,0,0,d+1,0⟩ : Q) [fm]⊢ ⟨e,0,1,d,0⟩ := by rcases e with _|e <;> rfl
theorem sR6 : (⟨e+1,0,c,0,0⟩ : Q) [fm]⊢ ⟨e,1,c+1,0,0⟩ := by rcases c with _|c <;> rfl

/-! ## Phase lemmas -/

/-- `R1,R2` odometer: consumes `d` and `e` together. -/
theorem lemS : ∀ k a b d e, (⟨e+k,b,1,d+k,a⟩ : Q) [fm]⊢* ⟨e,b+k,1,d,a+k⟩ := by
  intro k
  induction k with
  | zero => intro a b d e; finish
  | succ k ih =>
    intro a b d e
    rw [show d+(k+1) = (d+k)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    apply stepStar_trans (step_stepStar sR1)
    apply stepStar_trans (step_stepStar (sR2a (a := a+1) (b := b+1) (d := d+k) (e := e+k)))
    rw [show a+(k+1) = (a+1)+k from by ring, show b+(k+1) = (b+1)+k from by ring]
    exact ih (a+1) (b+1) d e

/-- `R2` sweep: moves `e` into `c` while `d = 0`. -/
theorem lemR2 : ∀ k a b c, (⟨k,b+k,c,0,a⟩ : Q) [fm]⊢* ⟨0,b,c+k,0,a⟩ := by
  intro k
  induction k with
  | zero => intro a b c; finish
  | succ k ih =>
    intro a b c
    rw [show b+(k+1) = (b+k)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR2b (a := a) (b := b+k) (c := c) (e := k)))
    rw [show c+(k+1) = (c+1)+k from by ring]
    exact ih a b (c+1)

/-- `R3,R1` refill: consumes `c` while `d = 0`, growing `a` and `b`. -/
theorem lemT : ∀ k a b c, (⟨0,b+1,c+k,0,a⟩ : Q) [fm]⊢* ⟨0,b+1+k,c,0,a+k⟩ := by
  intro k
  induction k with
  | zero => intro a b c; finish
  | succ k ih =>
    intro a b c
    rw [show c+(k+1) = (c+k)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR3 (a := a) (b := b) (c := (c+k)+1)))
    apply stepStar_trans (step_stepStar (sR1 (a := a) (b := b) (c := c+k) (d := 0) (e := 0)))
    rw [show a+(k+1) = (a+1)+k from by ring, show b+1+(k+1) = (b+1)+1+k from by ring]
    exact ih (a+1) (b+1) c

/-- `R3` drain: moves `b` into `d`. -/
theorem lemR3drain : ∀ k a d, (⟨0,k,0,d,a⟩ : Q) [fm]⊢* ⟨0,0,0,d+k,a⟩ := by
  intro k
  induction k with
  | zero => intro a d; finish
  | succ k ih =>
    intro a d
    apply stepStar_trans (step_stepStar (sR3z (a := a) (b := k) (d := d)))
    rw [show d+(k+1) = (d+1)+k from by ring]
    exact ih a (d+1)

/-- `R4` drain (with `c = 0`): moves `a` into `e`. -/
theorem lemR4d : ∀ k d e, (⟨e,0,0,d,k⟩ : Q) [fm]⊢* ⟨e+k,0,0,d,0⟩ := by
  intro k
  induction k with
  | zero => intro d e; finish
  | succ k ih =>
    intro d e
    apply stepStar_trans (step_stepStar (sR4d (a := k) (d := d) (e := e)))
    rw [show e+(k+1) = (e+1)+k from by ring]
    exact ih d (e+1)

/-- `R4` drain (with `d = 0`): moves `a` into `e`. -/
theorem lemR4c : ∀ k c e, (⟨e,0,c,0,k⟩ : Q) [fm]⊢* ⟨e+k,0,c,0,0⟩ := by
  intro k
  induction k with
  | zero => intro c e; finish
  | succ k ih =>
    intro c e
    apply stepStar_trans (step_stepStar (sR4c (a := k) (c := c) (e := e)))
    rw [show e+(k+1) = (e+1)+k from by ring]
    exact ih c (e+1)

/-- `R6,R2` sweep: moves `e` (in pairs) into `c` while `d = 0`. -/
theorem lemU : ∀ k c e, (⟨e+2*k,0,c,0,0⟩ : Q) [fm]⊢* ⟨e,0,c+2*k,0,0⟩ := by
  intro k
  induction k with
  | zero => intro c e; rw [show e+2*0 = e from by ring, show c+2*0 = c from by ring]; finish
  | succ k ih =>
    intro c e
    rw [show e+2*(k+1) = (e+2*k+1)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR6 (c := c) (e := e+2*k+1)))
    apply stepStar_trans (step_stepStar (sR2b (a := 0) (b := 0) (c := c+1) (e := e+2*k)))
    rw [show c+2*(k+1) = (c+2)+2*k from by ring]
    exact ih (c+2) e

/-- `R1,R3` refill: consumes `c` while `d = 1`, growing `a` and `b`. -/
theorem lemV : ∀ k a b c, (⟨0,b,c+k,1,a⟩ : Q) [fm]⊢* ⟨0,b+k,c,1,a+k⟩ := by
  intro k
  induction k with
  | zero => intro a b c; finish
  | succ k ih =>
    intro a b c
    rw [show c+(k+1) = (c+k)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR1 (a := a) (b := b) (c := c+k) (d := 0) (e := 0)))
    apply stepStar_trans (step_stepStar (sR3 (a := a+1) (b := b+1) (c := c+k)))
    rw [show a+(k+1) = (a+1)+k from by ring, show b+(k+1) = (b+1)+k from by ring]
    exact ih (a+1) (b+1) c

/-! ## Macro transitions -/

/-- Non-doubling macro: `e` increments by one. -/
theorem macroN : ∀ m f, f ≤ 2*m →
    (⟨2*m+1+f,0,0,2*m+2,0⟩ : Q) [fm]⊢⁺ ⟨2*m+2+f,0,0,2*m+2,0⟩ := by
  intro m f hf
  obtain ⟨g, hg⟩ : ∃ g, 2*m = f+g := ⟨2*m-f, by omega⟩
  have hL : (⟨2*m+1+f,0,0,2*m+2,0⟩ : Q) = ⟨2*f+g+1,0,0,f+g+2,0⟩ := by
    simp only [Prod.mk.injEq, and_true, true_and]; omega
  have hR : (⟨2*m+2+f,0,0,2*m+2,0⟩ : Q) = ⟨2*f+g+2,0,0,f+g+2,0⟩ := by
    simp only [Prod.mk.injEq, and_true, true_and]; omega
  rw [hL, hR]
  refine step_stepStar_stepPlus (sR5 (d := f+g+1) (e := 2*f+g+1)) ?_
  have hS : (⟨2*f+g+1,0,1,f+g+1,0⟩ : Q) [fm]⊢* ⟨f,f+g+1,1,0,f+g+1⟩ := by
    have h := lemS (f+g+1) 0 0 0 f
    rw [show (0:ℕ)+(f+g+1) = f+g+1 from by ring,
        show f+(f+g+1) = 2*f+g+1 from by ring] at h
    exact h
  have hR2 : (⟨f,f+g+1,1,0,f+g+1⟩ : Q) [fm]⊢* ⟨0,g+1,f+1,0,f+g+1⟩ := by
    have h := lemR2 f (f+g+1) (g+1) 1
    rw [show (g+1)+f = f+g+1 from by ring, show (1:ℕ)+f = f+1 from by ring] at h
    exact h
  have hT : (⟨0,g+1,f+1,0,f+g+1⟩ : Q) [fm]⊢* ⟨0,f+g+2,0,0,2*f+g+2⟩ := by
    have h := lemT (f+1) (f+g+1) g 0
    rw [show (0:ℕ)+(f+1) = f+1 from by ring, show (f+g+1)+(f+1) = 2*f+g+2 from by ring,
        show (g+1)+(f+1) = f+g+2 from by ring] at h
    exact h
  have hR3 : (⟨0,f+g+2,0,0,2*f+g+2⟩ : Q) [fm]⊢* ⟨0,0,0,f+g+2,2*f+g+2⟩ := by
    have h := lemR3drain (f+g+2) (2*f+g+2) 0
    rw [show (0:ℕ)+(f+g+2) = f+g+2 from by ring] at h
    exact h
  have hR4 : (⟨0,0,0,f+g+2,2*f+g+2⟩ : Q) [fm]⊢* ⟨2*f+g+2,0,0,f+g+2,0⟩ := by
    have h := lemR4d (2*f+g+2) (f+g+2) 0
    rw [show (0:ℕ)+(2*f+g+2) = 2*f+g+2 from by ring] at h
    exact h
  exact stepStar_trans hS (stepStar_trans hR2 (stepStar_trans hT (stepStar_trans hR3 hR4)))

/-- Doubling macro: `d` doubles when `f = 2m+1`. -/
theorem macroD : ∀ m, (⟨4*m+2,0,0,2*m+2,0⟩ : Q) [fm]⊢⁺ ⟨4*m+3,0,0,4*m+4,0⟩ := by
  intro m
  refine step_stepStar_stepPlus (sR5 (d := 2*m+1) (e := 4*m+2)) ?_
  have hS : (⟨4*m+2,0,1,2*m+1,0⟩ : Q) [fm]⊢* ⟨2*m+1,2*m+1,1,0,2*m+1⟩ := by
    have h := lemS (2*m+1) 0 0 0 (2*m+1)
    rw [show (0:ℕ)+(2*m+1) = 2*m+1 from by ring,
        show (2*m+1)+(2*m+1) = 4*m+2 from by ring] at h
    exact h
  have hR2 : (⟨2*m+1,2*m+1,1,0,2*m+1⟩ : Q) [fm]⊢* ⟨0,0,2*m+2,0,2*m+1⟩ := by
    have h := lemR2 (2*m+1) (2*m+1) 0 1
    rw [show (0:ℕ)+(2*m+1) = 2*m+1 from by ring, show (1:ℕ)+(2*m+1) = 2*m+2 from by ring] at h
    exact h
  have hD1 : (⟨0,0,2*m+2,0,2*m+1⟩ : Q) [fm]⊢* ⟨2*m+1,0,2*m+2,0,0⟩ := by
    have h := lemR4c (2*m+1) (2*m+2) 0
    rw [show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at h
    exact h
  have hU : (⟨2*m+1,0,2*m+2,0,0⟩ : Q) [fm]⊢* ⟨1,0,4*m+2,0,0⟩ := by
    have h := lemU m (2*m+2) 1
    rw [show (1:ℕ)+2*m = 2*m+1 from by ring, show (2*m+2)+2*m = 4*m+2 from by ring] at h
    exact h
  have hD3 : (⟨1,0,4*m+2,0,0⟩ : Q) [fm]⊢* ⟨0,0,4*m+3,1,0⟩ :=
    stepStar_trans (step_stepStar (sR6 (c := 4*m+2) (e := 0)))
      (step_stepStar (sR3 (a := 0) (b := 0) (c := 4*m+3)))
  have hV : (⟨0,0,4*m+3,1,0⟩ : Q) [fm]⊢* ⟨0,4*m+2,1,1,4*m+2⟩ := by
    have h := lemV (4*m+2) 0 0 1
    rw [show (1:ℕ)+(4*m+2) = 4*m+3 from by ring, show (0:ℕ)+(4*m+2) = 4*m+2 from by ring] at h
    exact h
  have hR1 : (⟨0,4*m+2,1,1,4*m+2⟩ : Q) [fm]⊢* ⟨0,4*m+4,0,0,4*m+3⟩ :=
    step_stepStar (sR1 (a := 4*m+2) (b := 4*m+2) (c := 0) (d := 0) (e := 0))
  have hR3 : (⟨0,4*m+4,0,0,4*m+3⟩ : Q) [fm]⊢* ⟨0,0,0,4*m+4,4*m+3⟩ := by
    have h := lemR3drain (4*m+4) (4*m+3) 0
    rw [show (0:ℕ)+(4*m+4) = 4*m+4 from by ring] at h
    exact h
  have hR4 : (⟨0,0,0,4*m+4,4*m+3⟩ : Q) [fm]⊢* ⟨4*m+3,0,0,4*m+4,0⟩ := by
    have h := lemR4d (4*m+3) (4*m+4) 0
    rw [show (0:ℕ)+(4*m+3) = 4*m+3 from by ring] at h
    exact h
  exact stepStar_trans hS (stepStar_trans hR2 (stepStar_trans hD1 (stepStar_trans hU
    (stepStar_trans hD3 (stepStar_trans hV (stepStar_trans hR1 (stepStar_trans hR3 hR4)))))))

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨1,0,0,2,0⟩) (by execute fm 6)
  apply progress_nonhalt (P := fun q => ∃ m f, f ≤ 2*m+1 ∧ q = ⟨2*m+1+f,0,0,2*m+2,0⟩)
  · rintro q ⟨m, f, hf, rfl⟩
    rcases Nat.lt_or_ge f (2*m+1) with h | h
    · refine ⟨⟨2*m+2+f,0,0,2*m+2,0⟩, ⟨m, f+1, by omega, ?_⟩, ?_⟩
      · simp only [Q, Prod.mk.injEq, and_true]; omega
      · exact macroN m f (by omega)
    · have hfe : f = 2*m+1 := by omega
      subst hfe
      refine ⟨⟨4*m+3,0,0,4*m+4,0⟩, ⟨2*m+1, 0, by omega, ?_⟩, ?_⟩
      · simp only [Q, Prod.mk.injEq, and_true, true_and]; omega
      · have hlhs : (⟨2*m+1+(2*m+1),0,0,2*m+2,0⟩ : Q) = ⟨4*m+2,0,0,2*m+2,0⟩ := by
          simp only [Prod.mk.injEq, and_true]; omega
        rw [hlhs]; exact macroD m
  · exact ⟨0, 0, by omega, rfl⟩

end Sz23_694_unofficial_691
