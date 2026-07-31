import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #479: [7/15, 18/77, 11/3, 5/2, 7/11, 21/5]

Vector representation:
```
 0 -1 -1  1  0
 1  2  0 -1 -1
 0 -1  0  0  1
-1  0  1  0  0
 0  0  0  1 -1
 0  1 -1  1  0
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the reachable orbit passes through the canonical
family `(0,0,C,0,E)` with `E` even (a power of two in the reachable orbit) and
`E-1 ≤ C ≤ 2E-2`.  Parameterizing `E = 2m+2` and `C = 2m+1+f` (so `0 ≤ f ≤ 2m+1`),
one macro step maps

* `(0,0,2m+1+f,0,2m+2) ⊢⁺ (0,0,2m+2+f,0,2m+2)` when `f ≤ 2m` (`C` increments), and
* `(0,0,4m+2,0,2m+2) ⊢⁺ (0,0,4m+3,0,4m+4)` when `f = 2m+1` (`E` doubles).

This machine is the fraction-order swap of #474 (`11/3` and `18/77` exchanged), which
flips the priority of the `b`-drain rule (`11/3`) below the `(d,e)`-consuming rule
(`18/77`).  The canonical family and induced map are unchanged, but the internal drain
becomes an `RC/RB` alternation `(A,B,0,D,E) ⊢* (A+D, B+D+E, 0,0,0)` (rule `18/77`
firing whenever `d,e ≥ 1`, and `11/3` refilling `e` from `b` whenever `e = 0`).  Both
branches keep the state inside the family, so from the bootstrap state `(0,0,1,0,2)`
the machine runs forever: `E` runs through the powers of two while `C` counts, and the
state never reaches an all-zero (halting) configuration.

Author: Claude
Tokens used: 121177
-/

namespace Sz23_694_unofficial_479

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-! ## Robust single-step lemmas -/

/-- `RA` (7/15), top priority: consumes `b,c`, produces `d`. -/
theorem sRA : (⟨a,b+1,c+1,d,e⟩ : Q) [fm]⊢ ⟨a,b,c,d+1,e⟩ := rfl
/-- `RC` (18/77) with `b = 0`: consumes `d,e`, produces `a` and `b+2`. -/
theorem sRCb0 : (⟨a,0,c,d+1,e+1⟩ : Q) [fm]⊢ ⟨a+1,2,c,d,e⟩ := by rcases c with _|c <;> rfl
/-- `RC` (18/77) with `c = 0`: consumes `d,e`, produces `a` and `b+2`. -/
theorem sRCc0 : (⟨a,b,0,d+1,e+1⟩ : Q) [fm]⊢ ⟨a+1,b+2,0,d,e⟩ := by rcases b with _|b <;> rfl
/-- `RB` (11/3) with `c = 0`, `e = 0`: moves one `b` into `e`. -/
theorem sRBe0 : (⟨a,b+1,0,d,0⟩ : Q) [fm]⊢ ⟨a,b,0,d,1⟩ := by rcases d with _|d <;> rfl
/-- `RB` (11/3) with `c = 0`, `d = 0`: moves one `b` into `e`. -/
theorem sRBd0 : (⟨a,b+1,0,0,e⟩ : Q) [fm]⊢ ⟨a,b,0,0,e+1⟩ := by rcases e with _|e <;> rfl
/-- `RD` (5/2) with `d = 0`: moves one `a` into `c`. -/
theorem sRDd0 : (⟨a+1,0,c,0,e⟩ : Q) [fm]⊢ ⟨a,0,c+1,0,e⟩ := by
  rcases c with _|c <;> rcases e with _|e <;> rfl
/-- `RD` (5/2) with `e = 0`: moves one `a` into `c`. -/
theorem sRDe0 : (⟨a+1,0,c,d,0⟩ : Q) [fm]⊢ ⟨a,0,c+1,d,0⟩ := by
  rcases c with _|c <;> rcases d with _|d <;> rfl
/-- `RE` (7/11): moves one `e` into `d`. -/
theorem sRE : (⟨0,0,c,0,e+1⟩ : Q) [fm]⊢ ⟨0,0,c,1,e⟩ := by rcases c with _|c <;> rfl
/-- `RF` (21/5): consumes one `c`, produces `b` and `d`. -/
theorem sRF : (⟨0,0,c+1,d,0⟩ : Q) [fm]⊢ ⟨0,1,c,d+1,0⟩ := by rcases d with _|d <;> rfl

/-! ## Phase lemmas -/

/-- `RA,RA,RC` odometer: consumes `c` (in pairs) and `e` together, growing `a` and `d`. -/
theorem superR : ∀ k a c d e, (⟨a,2,c+2*k,d,e+k⟩ : Q) [fm]⊢* ⟨a+k,2,c,d+k,e⟩ := by
  intro k
  induction k with
  | zero => intro a c d e; finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    apply stepStar_trans (step_stepStar (sRA (a:=a) (b:=1) (c:=c+2*k+1) (d:=d) (e:=(e+k)+1)))
    apply stepStar_trans (step_stepStar (sRA (a:=a) (b:=0) (c:=c+2*k) (d:=d+1) (e:=(e+k)+1)))
    apply stepStar_trans (step_stepStar (sRCb0 (a:=a) (c:=c+2*k) (d:=d+1) (e:=e+k)))
    rw [show a+(k+1) = (a+1)+k from by ring, show d+(k+1) = (d+1)+k from by ring]
    exact ih (a+1) c (d+1) e

/-- Pure `RC` drain (with `c = 0`): consumes `e` against `d`, growing `a` and `b`. -/
theorem drainRCe : ∀ E A B D, (⟨A,B,0,D+E,E⟩ : Q) [fm]⊢* ⟨A+E,B+2*E,0,D,0⟩ := by
  intro E
  induction E with
  | zero => intro A B D; finish
  | succ E ih =>
    intro A B D
    rw [show D+(E+1) = (D+E)+1 from by ring]
    apply stepStar_trans (step_stepStar (sRCc0 (a:=A) (b:=B) (d:=D+E) (e:=E)))
    have h := ih (A+1) (B+2) D
    rw [show (A+1)+E = A+(E+1) from by ring, show (B+2)+2*E = B+2*(E+1) from by ring] at h
    exact h

/-- `RB,RC` pairs (with `c = 0`, `e = 0`): drains `d` into `a`, growing `b`. -/
theorem drainRCpair : ∀ D A B, (⟨A,B+1,0,D,0⟩ : Q) [fm]⊢* ⟨A+D,B+1+D,0,0,0⟩ := by
  intro D
  induction D with
  | zero => intro A B; finish
  | succ D ih =>
    intro A B
    apply stepStar_trans (step_stepStar (sRBe0 (a:=A) (b:=B) (d:=D+1)))
    apply stepStar_trans (step_stepStar (sRCc0 (a:=A) (b:=B) (d:=D) (e:=0)))
    have h := ih (A+1) (B+1)
    rw [show (A+1)+D = A+(D+1) from by ring, show (B+1)+1+D = B+1+(D+1) from by ring] at h
    exact h

/-- Combined `d`-drain: `(A,B+1,0,D+E,E) ⊢* (A+D+E, B+1+D+2E, 0,0,0)`. -/
theorem drainD : ∀ A B D E, (⟨A,B+1,0,D+E,E⟩ : Q) [fm]⊢* ⟨A+D+E,B+1+D+2*E,0,0,0⟩ := by
  intro A B D E
  have h1 : (⟨A,B+1,0,D+E,E⟩ : Q) [fm]⊢* ⟨A+E,B+1+2*E,0,D,0⟩ := drainRCe E A (B+1) D
  have h2 : (⟨A+E,B+1+2*E,0,D,0⟩ : Q) [fm]⊢* ⟨A+D+E,B+1+D+2*E,0,0,0⟩ := by
    have h := drainRCpair D (A+E) (B+2*E)
    rw [show B+2*E+1 = B+1+2*E from by ring, show (A+E)+D = A+D+E from by ring,
        show B+1+2*E+D = B+1+D+2*E from by ring] at h
    exact h
  exact stepStar_trans h1 h2

/-- `RB` drain (with `c = d = 0`): empties `b` into `e`. -/
theorem drainB : ∀ B A E, (⟨A,B,0,0,E⟩ : Q) [fm]⊢* ⟨A,0,0,0,E+B⟩ := by
  intro B
  induction B with
  | zero => intro A E; finish
  | succ B ih =>
    intro A E
    apply stepStar_trans (step_stepStar (sRBd0 (a:=A) (b:=B) (e:=E)))
    have h := ih A (E+1)
    rw [show (E+1)+B = E+(B+1) from by ring] at h
    exact h

/-- `RD` sweep (with `d = 0`): moves `a` into `c`. -/
theorem sweepAd0 : ∀ A c E, (⟨A,0,c,0,E⟩ : Q) [fm]⊢* ⟨0,0,c+A,0,E⟩ := by
  intro A
  induction A with
  | zero => intro c E; finish
  | succ A ih =>
    intro c E
    apply stepStar_trans (step_stepStar (sRDd0 (a:=A) (c:=c) (e:=E)))
    rw [show c+(A+1) = (c+1)+A from by ring]
    exact ih (c+1) E

/-- `RD` sweep (with `e = 0`): moves `a` into `c`. -/
theorem sweepAe0 : ∀ A c d, (⟨A,0,c,d,0⟩ : Q) [fm]⊢* ⟨0,0,c+A,d,0⟩ := by
  intro A
  induction A with
  | zero => intro c d; finish
  | succ A ih =>
    intro c d
    apply stepStar_trans (step_stepStar (sRDe0 (a:=A) (c:=c) (d:=d)))
    rw [show c+(A+1) = (c+1)+A from by ring]
    exact ih (c+1) d

/-- `RF,RA` chain: moves `c` (in pairs) into `d` while `a = b = e = 0`. -/
theorem RFRAchain : ∀ k c d, (⟨0,0,c+2*k,d,0⟩ : Q) [fm]⊢* ⟨0,0,c,d+2*k,0⟩ := by
  intro k
  induction k with
  | zero => intro c d; finish
  | succ k ih =>
    intro c d
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring]
    apply stepStar_trans (step_stepStar (sRF (c:=c+2*k+1) (d:=d)))
    apply stepStar_trans (step_stepStar (sRA (a:=0) (b:=0) (c:=c+2*k) (d:=d+1) (e:=0)))
    rw [show d+2*(k+1) = (d+2)+2*k from by ring]
    exact ih c (d+2)

/-! ## Macro transitions -/

/-- Non-doubling macro, even `f = 2j` (`C` odd): `C` increments by one. -/
theorem macroEvenF (j g : ℕ) :
    (⟨0,0,4*j+2*g+1,0,2*j+2*g+2⟩ : Q) [fm]⊢⁺ ⟨0,0,4*j+2*g+2,0,2*j+2*g+2⟩ := by
  have hopen : (⟨0,0,4*j+2*g+1,0,2*j+2*g+2⟩ : Q) [fm]⊢⁺ ⟨1,2,4*j+2*g+1,0,2*j+2*g⟩ := by
    refine step_stepStar_stepPlus (sRE (c:=4*j+2*g+1) (e:=2*j+2*g+1)) ?_
    exact step_stepStar (sRCb0 (a:=0) (c:=4*j+2*g+1) (d:=0) (e:=2*j+2*g))
  apply stepPlus_stepStar_stepPlus hopen
  have hsuper : (⟨1,2,4*j+2*g+1,0,2*j+2*g⟩ : Q) [fm]⊢* ⟨2*j+g+1,2,1,2*j+g,g⟩ := by
    have h := superR (2*j+g) 1 1 0 g
    rw [show 1+2*(2*j+g) = 4*j+2*g+1 from by ring, show g+(2*j+g) = 2*j+2*g from by ring,
        show 1+(2*j+g) = 2*j+g+1 from by ring, show 0+(2*j+g) = 2*j+g from by ring] at h
    exact h
  have hRA : (⟨2*j+g+1,2,1,2*j+g,g⟩ : Q) [fm]⊢* ⟨2*j+g+1,1,0,2*j+g+1,g⟩ :=
    step_stepStar (sRA (a:=2*j+g+1) (b:=1) (c:=0) (d:=2*j+g) (e:=g))
  have hdrain : (⟨2*j+g+1,1,0,2*j+g+1,g⟩ : Q) [fm]⊢* ⟨4*j+2*g+2,2*j+2*g+2,0,0,0⟩ := by
    have h := drainD (2*j+g+1) 0 (2*j+1) g
    rw [show (2*j+1)+g = 2*j+g+1 from by ring,
        show 2*j+g+1+(2*j+1)+g = 4*j+2*g+2 from by ring,
        show 0+1+(2*j+1)+2*g = 2*j+2*g+2 from by ring] at h
    exact h
  have hdrainB : (⟨4*j+2*g+2,2*j+2*g+2,0,0,0⟩ : Q) [fm]⊢* ⟨4*j+2*g+2,0,0,0,2*j+2*g+2⟩ := by
    have h := drainB (2*j+2*g+2) (4*j+2*g+2) 0
    rw [show 0+(2*j+2*g+2) = 2*j+2*g+2 from by ring] at h
    exact h
  have hsweep : (⟨4*j+2*g+2,0,0,0,2*j+2*g+2⟩ : Q) [fm]⊢* ⟨0,0,4*j+2*g+2,0,2*j+2*g+2⟩ := by
    have h := sweepAd0 (4*j+2*g+2) 0 (2*j+2*g+2)
    rw [show 0+(4*j+2*g+2) = 4*j+2*g+2 from by ring] at h
    exact h
  exact stepStar_trans hsuper (stepStar_trans hRA (stepStar_trans hdrain
    (stepStar_trans hdrainB hsweep)))

/-- Non-doubling macro, odd `f = 2j+1` (`C` even): `C` increments by one. -/
theorem macroOddF (j g : ℕ) :
    (⟨0,0,4*j+2*g+4,0,2*j+2*g+4⟩ : Q) [fm]⊢⁺ ⟨0,0,4*j+2*g+5,0,2*j+2*g+4⟩ := by
  have hopen : (⟨0,0,4*j+2*g+4,0,2*j+2*g+4⟩ : Q) [fm]⊢⁺ ⟨1,2,4*j+2*g+4,0,2*j+2*g+2⟩ := by
    refine step_stepStar_stepPlus (sRE (c:=4*j+2*g+4) (e:=2*j+2*g+3)) ?_
    exact step_stepStar (sRCb0 (a:=0) (c:=4*j+2*g+4) (d:=0) (e:=2*j+2*g+2))
  apply stepPlus_stepStar_stepPlus hopen
  have hsuper : (⟨1,2,4*j+2*g+4,0,2*j+2*g+2⟩ : Q) [fm]⊢* ⟨2*j+g+3,2,0,2*j+g+2,g⟩ := by
    have h := superR (2*j+g+2) 1 0 0 g
    rw [show 0+2*(2*j+g+2) = 4*j+2*g+4 from by ring, show g+(2*j+g+2) = 2*j+2*g+2 from by ring,
        show 1+(2*j+g+2) = 2*j+g+3 from by ring, show 0+(2*j+g+2) = 2*j+g+2 from by ring] at h
    exact h
  have hdrain : (⟨2*j+g+3,2,0,2*j+g+2,g⟩ : Q) [fm]⊢* ⟨4*j+2*g+5,2*j+2*g+4,0,0,0⟩ := by
    have h := drainD (2*j+g+3) 1 (2*j+2) g
    rw [show (2*j+2)+g = 2*j+g+2 from by ring,
        show 2*j+g+3+(2*j+2)+g = 4*j+2*g+5 from by ring,
        show 1+1+(2*j+2)+2*g = 2*j+2*g+4 from by ring] at h
    exact h
  have hdrainB : (⟨4*j+2*g+5,2*j+2*g+4,0,0,0⟩ : Q) [fm]⊢* ⟨4*j+2*g+5,0,0,0,2*j+2*g+4⟩ := by
    have h := drainB (2*j+2*g+4) (4*j+2*g+5) 0
    rw [show 0+(2*j+2*g+4) = 2*j+2*g+4 from by ring] at h
    exact h
  have hsweep : (⟨4*j+2*g+5,0,0,0,2*j+2*g+4⟩ : Q) [fm]⊢* ⟨0,0,4*j+2*g+5,0,2*j+2*g+4⟩ := by
    have h := sweepAd0 (4*j+2*g+5) 0 (2*j+2*g+4)
    rw [show 0+(4*j+2*g+5) = 4*j+2*g+5 from by ring] at h
    exact h
  exact stepStar_trans hsuper (stepStar_trans hdrain (stepStar_trans hdrainB hsweep))

/-- Doubling macro: `E` doubles when `f = 2m+1`. -/
theorem macroDouble (m : ℕ) :
    (⟨0,0,4*m+2,0,2*m+2⟩ : Q) [fm]⊢⁺ ⟨0,0,4*m+3,0,4*m+4⟩ := by
  have hopen : (⟨0,0,4*m+2,0,2*m+2⟩ : Q) [fm]⊢⁺ ⟨1,2,4*m+2,0,2*m⟩ := by
    refine step_stepStar_stepPlus (sRE (c:=4*m+2) (e:=2*m+1)) ?_
    exact step_stepStar (sRCb0 (a:=0) (c:=4*m+2) (d:=0) (e:=2*m))
  apply stepPlus_stepStar_stepPlus hopen
  have hsuper : (⟨1,2,4*m+2,0,2*m⟩ : Q) [fm]⊢* ⟨2*m+1,2,2,2*m,0⟩ := by
    have h := superR (2*m) 1 2 0 0
    rw [show 2+2*(2*m) = 4*m+2 from by ring, show 0+2*m = 2*m from by ring,
        show 1+2*m = 2*m+1 from by ring] at h
    exact h
  have hRA : (⟨2*m+1,2,2,2*m,0⟩ : Q) [fm]⊢* ⟨2*m+1,0,0,2*m+2,0⟩ := by
    apply stepStar_trans (step_stepStar (sRA (a:=2*m+1) (b:=1) (c:=1) (d:=2*m) (e:=0)))
    have h := step_stepStar (sRA (a:=2*m+1) (b:=0) (c:=0) (d:=2*m+1) (e:=0))
    rw [show (2*m+1)+1 = 2*m+2 from by ring] at h
    exact h
  have hsweep1 : (⟨2*m+1,0,0,2*m+2,0⟩ : Q) [fm]⊢* ⟨0,0,2*m+1,2*m+2,0⟩ := by
    have h := sweepAe0 (2*m+1) 0 (2*m+2)
    rw [show 0+(2*m+1) = 2*m+1 from by ring] at h
    exact h
  have hchain : (⟨0,0,2*m+1,2*m+2,0⟩ : Q) [fm]⊢* ⟨0,0,1,4*m+2,0⟩ := by
    have h := RFRAchain m 1 (2*m+2)
    rw [show 1+2*m = 2*m+1 from by ring, show (2*m+2)+2*m = 4*m+2 from by ring] at h
    exact h
  have hRF : (⟨0,0,1,4*m+2,0⟩ : Q) [fm]⊢* ⟨0,0,0,4*m+3,1⟩ := by
    apply stepStar_trans (step_stepStar (sRF (c:=0) (d:=4*m+2)))
    have h := step_stepStar (sRBe0 (a:=0) (b:=0) (d:=4*m+3))
    rw [show (4*m+2)+1 = 4*m+3 from by ring] at h
    exact h
  have hRC : (⟨0,0,0,4*m+3,1⟩ : Q) [fm]⊢* ⟨1,2,0,4*m+2,0⟩ := by
    have h := step_stepStar (sRCc0 (a:=0) (b:=0) (d:=4*m+2) (e:=0))
    rw [show (4*m+2)+1 = 4*m+3 from by ring] at h
    exact h
  have hdrain : (⟨1,2,0,4*m+2,0⟩ : Q) [fm]⊢* ⟨4*m+3,4*m+4,0,0,0⟩ := by
    have h := drainD 1 1 (4*m+2) 0
    rw [show (4*m+2)+0 = 4*m+2 from by ring, show 1+(4*m+2)+0 = 4*m+3 from by ring,
        show 1+1+(4*m+2)+2*0 = 4*m+4 from by ring] at h
    exact h
  have hdrainB : (⟨4*m+3,4*m+4,0,0,0⟩ : Q) [fm]⊢* ⟨4*m+3,0,0,0,4*m+4⟩ := by
    have h := drainB (4*m+4) (4*m+3) 0
    rw [show 0+(4*m+4) = 4*m+4 from by ring] at h
    exact h
  have hsweep2 : (⟨4*m+3,0,0,0,4*m+4⟩ : Q) [fm]⊢* ⟨0,0,4*m+3,0,4*m+4⟩ := by
    have h := sweepAd0 (4*m+3) 0 (4*m+4)
    rw [show 0+(4*m+3) = 4*m+3 from by ring] at h
    exact h
  exact stepStar_trans hsuper (stepStar_trans hRA (stepStar_trans hsweep1
    (stepStar_trans hchain (stepStar_trans hRF (stepStar_trans hRC
      (stepStar_trans hdrain (stepStar_trans hdrainB hsweep2)))))))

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

end Sz23_694_unofficial_479
