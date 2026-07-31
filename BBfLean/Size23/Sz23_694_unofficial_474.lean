import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #474: [7/15, 11/3, 18/77, 5/2, 7/11, 21/5]

Vector representation:
```
 0 -1 -1  1  0
 0 -1  0  0  1
 1  2  0 -1 -1
-1  0  1  0  0
 0  0  0  1 -1
 0  1 -1  1  0
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the reachable orbit passes through the canonical
family `(0,0,C,0,E)` with `E` even (a power of two in the reachable orbit) and
`E-1 ≤ C ≤ 2E-2`.  Parameterizing `E = 2m+2` and `C = 2m+1+f` (so `0 ≤ f ≤ 2m+1`),
one macro step (`R5`, an `R1,R1,R3` odometer that consumes `C` while `E` drains,
then an `R3,R2,R2` or `R2,R2,R3` refill and an `R4` sweep) maps

* `(0,0,2m+1+f,0,2m+2) ⊢⁺ (0,0,2m+2+f,0,2m+2)` when `f ≤ 2m` (`C` increments), and
* `(0,0,4m+2,0,2m+2) ⊢⁺ (0,0,4m+3,0,4m+4)` when `f = 2m+1` (`E` doubles, via an
  extra `R6,R1` sweep through a `(0,0,0,d,e)` refill).

Both branches keep the state inside the family, so from the bootstrap state
`(0,0,1,0,2)` the machine runs forever: `E` runs through the powers of two while `C`
counts, and the state never reaches an all-zero (halting) configuration.

Author: Claude Opus 4.8
Tokens used: 162673
-/

namespace Sz23_694_unofficial_474

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-! ## Robust single-step lemmas -/

theorem sR1 : (⟨a,b+1,c+1,d,e⟩ : Q) [fm]⊢ ⟨a,b,c,d+1,e⟩ := rfl
theorem sR2 : (⟨a,b+1,0,d,e⟩ : Q) [fm]⊢ ⟨a,b,0,d,e+1⟩ := by rcases d with _|d <;> rcases e with _|e <;> rfl
theorem sR3 : (⟨a,0,c,d+1,e+1⟩ : Q) [fm]⊢ ⟨a+1,2,c,d,e⟩ := by rcases c with _|c <;> rfl
theorem sR4e : (⟨a+1,0,c,0,e⟩ : Q) [fm]⊢ ⟨a,0,c+1,0,e⟩ := by rcases c with _|c <;> rcases e with _|e <;> rfl
theorem sR4d : (⟨a+1,0,c,d,0⟩ : Q) [fm]⊢ ⟨a,0,c+1,d,0⟩ := by rcases c with _|c <;> rcases d with _|d <;> rfl
theorem sR5 : (⟨0,0,c,0,e+1⟩ : Q) [fm]⊢ ⟨0,0,c,1,e⟩ := by rcases c with _|c <;> rfl
theorem sR6 : (⟨0,0,c+1,d,0⟩ : Q) [fm]⊢ ⟨0,1,c,d+1,0⟩ := by rcases d with _|d <;> rfl

/-! ## Phase lemmas -/

/-- `R1,R1,R3` odometer: consumes `c` (in pairs) and `e` together, growing `a` and `d`. -/
theorem superR : ∀ k a c d e, (⟨a,2,c+2*k,d,e+k⟩ : Q) [fm]⊢* ⟨a+k,2,c,d+k,e⟩ := by
  intro k
  induction k with
  | zero => intro a c d e; finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR1 (a:=a) (b:=1) (c:=c+2*k+1) (d:=d) (e:=(e+k)+1)))
    apply stepStar_trans (step_stepStar (sR1 (a:=a) (b:=0) (c:=c+2*k) (d:=d+1) (e:=(e+k)+1)))
    apply stepStar_trans (step_stepStar (sR3 (a:=a) (c:=c+2*k) (d:=d+1) (e:=e+k)))
    rw [show a+(k+1) = (a+1)+k from by ring, show d+(k+1) = (d+1)+k from by ring]
    exact ih (a+1) c (d+1) e

/-- `R1,R2` cleanup: from a single leftover `c` produce a clean `(a,0,0,·,·)`. -/
theorem cleanEven : ∀ a d e, (⟨a,2,1,d,e⟩ : Q) [fm]⊢* ⟨a,0,0,d+1,e+1⟩ := by
  intro a d e
  apply stepStar_trans (step_stepStar (sR1 (a:=a) (b:=1) (c:=0) (d:=d) (e:=e)))
  exact step_stepStar (sR2 (a:=a) (b:=0) (d:=d+1) (e:=e))

/-- `R3,R2,R2` drain: moves `d` into `a`, with `e` incrementing. -/
theorem drainOcore : ∀ k a e, (⟨a,0,0,k,e+1⟩ : Q) [fm]⊢* ⟨a+k,0,0,0,e+1+k⟩ := by
  intro k
  induction k with
  | zero => intro a e; finish
  | succ k ih =>
    intro a e
    apply stepStar_trans (step_stepStar (sR3 (a:=a) (c:=0) (d:=k) (e:=e)))
    apply stepStar_trans (step_stepStar (sR2 (a:=a+1) (b:=1) (d:=k) (e:=e)))
    apply stepStar_trans (step_stepStar (sR2 (a:=a+1) (b:=0) (d:=k) (e:=e+1)))
    rw [show a+(k+1) = (a+1)+k from by ring, show e+1+(k+1) = (e+1)+1+k from by ring]
    exact ih (a+1) (e+1)

/-- `R2,R2,R3` drain: moves `d` into `a`, keeping `b = 2`. -/
theorem drainEcore : ∀ k a e, (⟨a,2,0,k,e⟩ : Q) [fm]⊢* ⟨a+k,2,0,0,e+k⟩ := by
  intro k
  induction k with
  | zero => intro a e; finish
  | succ k ih =>
    intro a e
    apply stepStar_trans (step_stepStar (sR2 (a:=a) (b:=1) (d:=k+1) (e:=e)))
    apply stepStar_trans (step_stepStar (sR2 (a:=a) (b:=0) (d:=k+1) (e:=e+1)))
    apply stepStar_trans (step_stepStar (sR3 (a:=a) (c:=0) (d:=k) (e:=e+1)))
    rw [show a+(k+1) = (a+1)+k from by ring, show e+(k+1) = (e+1)+k from by ring]
    exact ih (a+1) (e+1)

/-- Final `R2,R2`: empties `b = 2` into `e`. -/
theorem finalR2 : ∀ a e, (⟨a,2,0,0,e⟩ : Q) [fm]⊢* ⟨a,0,0,0,e+2⟩ := by
  intro a e
  apply stepStar_trans (step_stepStar (sR2 (a:=a) (b:=1) (d:=0) (e:=e)))
  exact step_stepStar (sR2 (a:=a) (b:=0) (d:=0) (e:=e+1))

/-- `R4` sweep (with `d = 0`): moves `a` into `c`. -/
theorem sweepE : ∀ k c e, (⟨k,0,c,0,e⟩ : Q) [fm]⊢* ⟨0,0,c+k,0,e⟩ := by
  intro k
  induction k with
  | zero => intro c e; finish
  | succ k ih =>
    intro c e
    apply stepStar_trans (step_stepStar (sR4e (a:=k) (c:=c) (e:=e)))
    rw [show c+(k+1) = (c+1)+k from by ring]
    exact ih (c+1) e

/-- `R4` sweep (with `e = 0`): moves `a` into `c`. -/
theorem sweepD : ∀ k c d, (⟨k,0,c,d,0⟩ : Q) [fm]⊢* ⟨0,0,c+k,d,0⟩ := by
  intro k
  induction k with
  | zero => intro c d; finish
  | succ k ih =>
    intro c d
    apply stepStar_trans (step_stepStar (sR4d (a:=k) (c:=c) (d:=d)))
    rw [show c+(k+1) = (c+1)+k from by ring]
    exact ih (c+1) d

/-- `R6,R1` sweep: moves `c` (in pairs) into `d` while `a = b = e = 0`. -/
theorem R6R1chain : ∀ k c d, (⟨0,0,c+2*k,d,0⟩ : Q) [fm]⊢* ⟨0,0,c,d+2*k,0⟩ := by
  intro k
  induction k with
  | zero => intro c d; finish
  | succ k ih =>
    intro c d
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring]
    apply stepStar_trans (step_stepStar (sR6 (c:=c+2*k+1) (d:=d)))
    apply stepStar_trans (step_stepStar (sR1 (a:=0) (b:=0) (c:=c+2*k) (d:=d+1) (e:=0)))
    rw [show d+2*(k+1) = (d+2)+2*k from by ring]
    exact ih c (d+2)

/-- `R1,R1` (in the doubling branch): empties `b = c = 2` into `d`. -/
theorem dR1R1 : ∀ a d, (⟨a,2,2,d,0⟩ : Q) [fm]⊢* ⟨a,0,0,d+2,0⟩ := by
  intro a d
  apply stepStar_trans (step_stepStar (sR1 (a:=a) (b:=1) (c:=1) (d:=d) (e:=0)))
  exact step_stepStar (sR1 (a:=a) (b:=0) (c:=0) (d:=d+1) (e:=0))

/-- `R6,R2` (in the doubling branch): moves the last `c` into the `(0,0,0,d,e)` refill. -/
theorem dR6R2 : ∀ d, (⟨0,0,1,d,0⟩ : Q) [fm]⊢* ⟨0,0,0,d+1,1⟩ := by
  intro d
  apply stepStar_trans (step_stepStar (sR6 (c:=0) (d:=d)))
  exact step_stepStar (sR2 (a:=0) (b:=0) (d:=d+1) (e:=0))

/-! ## Macro transitions -/

/-- Non-doubling macro, even `f = 2j` (`C` odd): `C` increments by one. -/
theorem macroEvenF (j g : ℕ) :
    (⟨0,0,4*j+2*g+1,0,2*j+2*g+2⟩ : Q) [fm]⊢⁺ ⟨0,0,4*j+2*g+2,0,2*j+2*g+2⟩ := by
  have hopen : (⟨0,0,4*j+2*g+1,0,2*j+2*g+2⟩ : Q) [fm]⊢⁺ ⟨1,2,4*j+2*g+1,0,2*j+2*g⟩ := by
    refine step_stepStar_stepPlus (sR5 (c:=4*j+2*g+1) (e:=2*j+2*g+1)) ?_
    exact step_stepStar (sR3 (a:=0) (c:=4*j+2*g+1) (d:=0) (e:=2*j+2*g))
  apply stepPlus_stepStar_stepPlus hopen
  have hsuper : (⟨1,2,4*j+2*g+1,0,2*j+2*g⟩ : Q) [fm]⊢* ⟨2*j+g+1,2,1,2*j+g,g⟩ := by
    have h := superR (2*j+g) 1 1 0 g
    rw [show 1+2*(2*j+g) = 4*j+2*g+1 from by ring, show g+(2*j+g) = 2*j+2*g from by ring,
        show 1+(2*j+g) = 2*j+g+1 from by ring, show 0+(2*j+g) = 2*j+g from by ring] at h
    exact h
  have hclean : (⟨2*j+g+1,2,1,2*j+g,g⟩ : Q) [fm]⊢* ⟨2*j+g+1,0,0,2*j+g+1,g+1⟩ :=
    cleanEven (2*j+g+1) (2*j+g) g
  have hdrain : (⟨2*j+g+1,0,0,2*j+g+1,g+1⟩ : Q) [fm]⊢* ⟨4*j+2*g+2,0,0,0,2*j+2*g+2⟩ := by
    have h := drainOcore (2*j+g+1) (2*j+g+1) g
    rw [show (2*j+g+1)+(2*j+g+1) = 4*j+2*g+2 from by ring,
        show g+1+(2*j+g+1) = 2*j+2*g+2 from by ring] at h
    exact h
  have hsweep : (⟨4*j+2*g+2,0,0,0,2*j+2*g+2⟩ : Q) [fm]⊢* ⟨0,0,4*j+2*g+2,0,2*j+2*g+2⟩ := by
    have h := sweepE (4*j+2*g+2) 0 (2*j+2*g+2)
    rw [show 0+(4*j+2*g+2) = 4*j+2*g+2 from by ring] at h
    exact h
  exact stepStar_trans hsuper (stepStar_trans hclean (stepStar_trans hdrain hsweep))

/-- Non-doubling macro, odd `f = 2j+1` (`C` even): `C` increments by one. -/
theorem macroOddF (j g : ℕ) :
    (⟨0,0,4*j+2*g+4,0,2*j+2*g+4⟩ : Q) [fm]⊢⁺ ⟨0,0,4*j+2*g+5,0,2*j+2*g+4⟩ := by
  have hopen : (⟨0,0,4*j+2*g+4,0,2*j+2*g+4⟩ : Q) [fm]⊢⁺ ⟨1,2,4*j+2*g+4,0,2*j+2*g+2⟩ := by
    refine step_stepStar_stepPlus (sR5 (c:=4*j+2*g+4) (e:=2*j+2*g+3)) ?_
    exact step_stepStar (sR3 (a:=0) (c:=4*j+2*g+4) (d:=0) (e:=2*j+2*g+2))
  apply stepPlus_stepStar_stepPlus hopen
  have hsuper : (⟨1,2,4*j+2*g+4,0,2*j+2*g+2⟩ : Q) [fm]⊢* ⟨2*j+g+3,2,0,2*j+g+2,g⟩ := by
    have h := superR (2*j+g+2) 1 0 0 g
    rw [show 0+2*(2*j+g+2) = 4*j+2*g+4 from by ring, show g+(2*j+g+2) = 2*j+2*g+2 from by ring,
        show 1+(2*j+g+2) = 2*j+g+3 from by ring, show 0+(2*j+g+2) = 2*j+g+2 from by ring] at h
    exact h
  have hdrain : (⟨2*j+g+3,2,0,2*j+g+2,g⟩ : Q) [fm]⊢* ⟨4*j+2*g+5,2,0,0,2*j+2*g+2⟩ := by
    have h := drainEcore (2*j+g+2) (2*j+g+3) g
    rw [show (2*j+g+3)+(2*j+g+2) = 4*j+2*g+5 from by ring,
        show g+(2*j+g+2) = 2*j+2*g+2 from by ring] at h
    exact h
  have hfinal : (⟨4*j+2*g+5,2,0,0,2*j+2*g+2⟩ : Q) [fm]⊢* ⟨4*j+2*g+5,0,0,0,2*j+2*g+4⟩ := by
    have h := finalR2 (4*j+2*g+5) (2*j+2*g+2)
    rw [show 2*j+2*g+2+2 = 2*j+2*g+4 from by ring] at h
    exact h
  have hsweep : (⟨4*j+2*g+5,0,0,0,2*j+2*g+4⟩ : Q) [fm]⊢* ⟨0,0,4*j+2*g+5,0,2*j+2*g+4⟩ := by
    have h := sweepE (4*j+2*g+5) 0 (2*j+2*g+4)
    rw [show 0+(4*j+2*g+5) = 4*j+2*g+5 from by ring] at h
    exact h
  exact stepStar_trans hsuper (stepStar_trans hdrain (stepStar_trans hfinal hsweep))

/-- Doubling macro: `E` doubles when `f = 2m+1`. -/
theorem macroDouble (m : ℕ) :
    (⟨0,0,4*m+2,0,2*m+2⟩ : Q) [fm]⊢⁺ ⟨0,0,4*m+3,0,4*m+4⟩ := by
  have hopen : (⟨0,0,4*m+2,0,2*m+2⟩ : Q) [fm]⊢⁺ ⟨1,2,4*m+2,0,2*m⟩ := by
    refine step_stepStar_stepPlus (sR5 (c:=4*m+2) (e:=2*m+1)) ?_
    exact step_stepStar (sR3 (a:=0) (c:=4*m+2) (d:=0) (e:=2*m))
  apply stepPlus_stepStar_stepPlus hopen
  have hsuper : (⟨1,2,4*m+2,0,2*m⟩ : Q) [fm]⊢* ⟨2*m+1,2,2,2*m,0⟩ := by
    have h := superR (2*m) 1 2 0 0
    rw [show 2+2*(2*m) = 4*m+2 from by ring, show 0+2*m = 2*m from by ring,
        show 1+2*m = 2*m+1 from by ring] at h
    exact h
  have hr1 : (⟨2*m+1,2,2,2*m,0⟩ : Q) [fm]⊢* ⟨2*m+1,0,0,2*m+2,0⟩ :=
    dR1R1 (2*m+1) (2*m)
  have hsweep1 : (⟨2*m+1,0,0,2*m+2,0⟩ : Q) [fm]⊢* ⟨0,0,2*m+1,2*m+2,0⟩ := by
    have h := sweepD (2*m+1) 0 (2*m+2)
    rw [show 0+(2*m+1) = 2*m+1 from by ring] at h
    exact h
  have hchain : (⟨0,0,2*m+1,2*m+2,0⟩ : Q) [fm]⊢* ⟨0,0,1,4*m+2,0⟩ := by
    have h := R6R1chain m 1 (2*m+2)
    rw [show 1+2*m = 2*m+1 from by ring, show (2*m+2)+2*m = 4*m+2 from by ring] at h
    exact h
  have hr6r2 : (⟨0,0,1,4*m+2,0⟩ : Q) [fm]⊢* ⟨0,0,0,4*m+3,1⟩ := by
    have h := dR6R2 (4*m+2)
    rw [show 4*m+2+1 = 4*m+3 from by ring] at h
    exact h
  have hdrain : (⟨0,0,0,4*m+3,1⟩ : Q) [fm]⊢* ⟨4*m+3,0,0,0,4*m+4⟩ := by
    have h := drainOcore (4*m+3) 0 0
    rw [show 0+(4*m+3) = 4*m+3 from by ring, show 0+1+(4*m+3) = 4*m+4 from by ring] at h
    exact h
  have hsweep2 : (⟨4*m+3,0,0,0,4*m+4⟩ : Q) [fm]⊢* ⟨0,0,4*m+3,0,4*m+4⟩ := by
    have h := sweepE (4*m+3) 0 (4*m+4)
    rw [show 0+(4*m+3) = 4*m+3 from by ring] at h
    exact h
  exact stepStar_trans hsuper (stepStar_trans hr1 (stepStar_trans hsweep1
    (stepStar_trans hchain (stepStar_trans hr6r2 (stepStar_trans hdrain hsweep2)))))

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,0,1,0,2⟩) (by execute fm 7)
  apply progress_nonhalt (P := fun q => ∃ m f, f ≤ 2*m+1 ∧ q = ⟨0,0,2*m+1+f,0,2*m+2⟩)
  · rintro q ⟨m, f, hf, rfl⟩
    rcases Nat.lt_or_ge f (2*m+1) with hlt | hge
    · obtain ⟨j, hj | hj⟩ : ∃ j, f = 2*j ∨ f = 2*j+1 := ⟨f/2, by omega⟩
      · obtain ⟨g, rfl⟩ : ∃ g, m = j+g := ⟨m-j, by omega⟩
        refine ⟨⟨0,0,4*j+2*g+2,0,2*j+2*g+2⟩, ⟨j+g, 2*j+1, by omega, by
          simp only [Q, Prod.mk.injEq]; and_intros <;> first | trivial | omega⟩, ?_⟩
        have hEq : (⟨0,0,2*(j+g)+1+f,0,2*(j+g)+2⟩ : Q) = ⟨0,0,4*j+2*g+1,0,2*j+2*g+2⟩ := by
          simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega
        rw [hEq]; exact macroEvenF j g
      · obtain ⟨g, rfl⟩ : ∃ g, m = j+1+g := ⟨m-j-1, by omega⟩
        refine ⟨⟨0,0,4*j+2*g+5,0,2*j+2*g+4⟩, ⟨j+1+g, 2*j+2, by omega, by
          simp only [Q, Prod.mk.injEq]; and_intros <;> first | trivial | omega⟩, ?_⟩
        have hEq : (⟨0,0,2*(j+1+g)+1+f,0,2*(j+1+g)+2⟩ : Q) = ⟨0,0,4*j+2*g+4,0,2*j+2*g+4⟩ := by
          simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega
        rw [hEq]; exact macroOddF j g
    · have hfe : f = 2*m+1 := by omega
      subst hfe
      refine ⟨⟨0,0,4*m+3,0,4*m+4⟩, ⟨2*m+1, 0, by omega, by
        simp only [Q, Prod.mk.injEq]; and_intros <;> first | trivial | omega⟩, ?_⟩
      have hEq : (⟨0,0,2*m+1+(2*m+1),0,2*m+2⟩ : Q) = ⟨0,0,4*m+2,0,2*m+2⟩ := by
        simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega
      rw [hEq]; exact macroDouble m
  · exact ⟨0, 0, by omega, rfl⟩

end Sz23_694_unofficial_474
