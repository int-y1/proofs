import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #631: [9/10, 55/21, 3773/5, 2/11, 25/2]

Vector representation:
```
-1  2 -1  0  0
 0 -1  1 -1  1
 0  0 -1  3  1
 1  0  0  0 -1
-1  0  2  0  0
```

This Fractran program doesn't halt. It is register-relabel *similar* to the proven cluster
member #613 (swap `a ↔ c`), but the fraction order flips the priority of the `b,d`-rule
(`R2`) over the `c`-rule (`R3`), so the machines are NOT conjugate as total functions and the
phase lemmas are re-derived here. The reachable orbit passes through canonical states
`(0,0,0,d,e)` with `d,e ≥ 1`. Each round first moves the counter `e` into the work register
`a` (rule `R4`), opens with `R5,R1,R1`, then runs interleaved `R2/R1` pairs that shift the
size register `d` and grow `b`, followed by a coupled `R2/R3` drain of `b` and `c`. In the
clean regime (`e ≤ d+2`) the round is the affine map `(d,e) ↦ (d+e+5, 3e-1)`; since `3e-1 ≡ 2
(mod 3)`, deep states (`e > d+2`) always satisfy `e ≡ 2 (mod 3)`, where the round runs a
base-3 odometer (`R5,R1,R1` repeated) and lands via `(d,e=3m+5) ↦ (2d+8m+15, 2d+8m+13)`, whose
output is again shallow. The invariant `P = (0,0,0,d,e)` with `d,e ≥ 1` and
`(e ≤ d+2 ∨ e ≡ 2 mod 3)` is closed under one round and contains the orbit; only the 3-step
bootstrap `(1,0,0,0,0) ⊢* (0,0,0,6,2)` is needed.

Author: Claude (Opus 4.8)
Tokens used: 159081
-/

namespace Sz23_694_unofficial_631

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+3, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Rule `R4` chain with `b = c = 0`: moves `e` into `a`. -/
theorem r4B0 : ∀ e a d, ((a,0,0,d,e):Q) [fm]⊢* (a+e,0,0,d,0) := by
  intro e; induction' e with e ih <;> intro a d
  · simp only [Nat.add_zero]; finish
  · have hstep : ((a,0,0,d,e+1):Q) [fm]⊢ (a+1,0,0,d,e) := by
      rcases a with _|a <;> rcases d with _|d <;> rfl
    have h := ih (a+1) d
    rw [show (a+1)+e = a+(e+1) from by ring] at h
    exact stepStar_trans (step_stepStar hstep) h

/-- Rule `R4` chain with `c = d = 0`: moves `e` into `a` (works for any `b`). -/
theorem r4D0 : ∀ e a b, ((a,b,0,0,e):Q) [fm]⊢* (a+e,b,0,0,0) := by
  intro e; induction' e with e ih <;> intro a b
  · simp only [Nat.add_zero]; finish
  · have hstep : ((a,b,0,0,e+1):Q) [fm]⊢ (a+1,b,0,0,e) := by
      rcases a with _|a <;> rcases b with _|b <;> rfl
    have h := ih (a+1) b
    rw [show (a+1)+e = a+(e+1) from by ring] at h
    exact stepStar_trans (step_stepStar hstep) h

/-- Opening `R5,R1,R1` block. -/
theorem open3 : ∀ a d, ((a+3,0,0,d,0):Q) [fm]⊢* (a,4,0,d,0) := by
  intro a d
  have h1 : ((a+3,0,0,d,0):Q) [fm]⊢ (a+2,0,2,d,0) := by rcases d with _|d <;> rfl
  have h2 : ((a+2,0,2,d,0):Q) [fm]⊢ (a+1,2,1,d,0) := by rfl
  have h3 : ((a+1,2,1,d,0):Q) [fm]⊢ (a,4,0,d,0) := by rfl
  exact stepStar_trans (step_stepStar h1) (stepStar_trans (step_stepStar h2) (step_stepStar h3))

/-- Interleaved `R2,R1` pairs: transfer `k` from `a` and `d`, growing `b` and the counter `e`. -/
theorem pair2 : ∀ k A B d ec, ((A+k, B+1, 0, d+k, ec):Q) [fm]⊢* (A, B+1+k, 0, d, ec+k) := by
  intro k; induction' k with k ih <;> intro A B d ec
  · simp only [Nat.add_zero]; finish
  · rw [show A+(k+1) = (A+k)+1 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    have hR2 : (((A+k)+1, B+1, 0, (d+k)+1, ec):Q) [fm]⊢ ((A+k)+1, B, 1, d+k, ec+1) := by rfl
    have hR1 : (((A+k)+1, B, 1, d+k, ec+1):Q) [fm]⊢ (A+k, B+2, 0, d+k, ec+1) := by rfl
    have h := ih A (B+1) d (ec+1)
    rw [show (B+1)+1+k = B+1+(k+1) from by ring, show (ec+1)+k = ec+(k+1) from by ring] at h
    exact stepStar_trans (step_stepStar hR2) (stepStar_trans (step_stepStar hR1) h)

/-- Base-3 odometer on `a`: `R5,R1,R1` block repeated, `b += 4` each, ending with `R5,R1`. -/
theorem odo : ∀ q b, ((3*q+2, b, 0, 0, 0):Q) [fm]⊢* (0, b+4*q+2, 1, 0, 0) := by
  intro q; induction' q with q ih <;> intro b
  · have hR5 : ((3*0+2, b, 0, 0, 0):Q) [fm]⊢ (1, b, 2, 0, 0) := by rcases b with _|b <;> rfl
    have hR1 : ((1, b, 2, 0, 0):Q) [fm]⊢ (0, b+2, 1, 0, 0) := by rfl
    rw [show b+4*0+2 = b+2 from by ring]
    exact stepStar_trans (step_stepStar hR5) (step_stepStar hR1)
  · rw [show 3*(q+1)+2 = (3*q+2)+3 from by ring]
    have hR5 : (((3*q+2)+3, b, 0, 0, 0):Q) [fm]⊢ ((3*q+2)+2, b, 2, 0, 0) := by
      rcases b with _|b <;> rfl
    have hR1a : (((3*q+2)+2, b, 2, 0, 0):Q) [fm]⊢ ((3*q+2)+1, b+2, 1, 0, 0) := by rfl
    have hR1b : (((3*q+2)+1, b+2, 1, 0, 0):Q) [fm]⊢ (3*q+2, b+4, 0, 0, 0) := by rfl
    have h := ih (b+4)
    rw [show (b+4)+4*q+2 = b+4*(q+1)+2 from by ring] at h
    exact stepStar_trans (step_stepStar hR5)
      (stepStar_trans (step_stepStar hR1a) (stepStar_trans (step_stepStar hR1b) h))

/-- Coupled `R2/R3` drain of `b` and `c` into `d` and the counter `e`. -/
theorem tail : ∀ N B c D E, 2*B+c ≤ N → (1 ≤ c ∨ 1 ≤ D ∨ B = 0) →
    ((0,B,c,D,E):Q) [fm]⊢* (0,0,0, D+2*B+3*c, E+2*B+c) := by
  intro N; induction' N with N ih
  · intro B c D E hN _
    obtain ⟨rfl,rfl⟩ : B = 0 ∧ c = 0 := by omega
    simp only [Nat.mul_zero, Nat.add_zero]; finish
  · intro B c D E hN hpre
    rcases B with _|B
    · rcases c with _|c
      · simp only [Nat.mul_zero, Nat.add_zero]; finish
      · have hR3 : ((0,0,c+1,D,E):Q) [fm]⊢ (0,0,c,D+3,E+1) := by rcases D with _|D <;> rfl
        have h := ih 0 c (D+3) (E+1) (by omega) (by omega)
        rw [show D+2*0+3*(c+1) = (D+3)+2*0+3*c from by ring,
            show E+2*0+(c+1) = (E+1)+2*0+c from by ring]
        exact stepStar_trans (step_stepStar hR3) h
    · rcases D with _|D
      · have hc : 1 ≤ c := by rcases hpre with h|h|h <;> omega
        obtain ⟨c,rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
        have hR3 : ((0,B+1,c+1,0,E):Q) [fm]⊢ (0,B+1,c,3,E+1) := by rfl
        have h := ih (B+1) c 3 (E+1) (by omega) (by omega)
        rw [show (0:ℕ)+2*(B+1)+3*(c+1) = 3+2*(B+1)+3*c from by ring,
            show E+2*(B+1)+(c+1) = (E+1)+2*(B+1)+c from by ring]
        exact stepStar_trans (step_stepStar hR3) h
      · have hR2 : ((0,B+1,c,D+1,E):Q) [fm]⊢ (0,B,c+1,D,E+1) := by rfl
        have h := ih B (c+1) D (E+1) (by omega) (by omega)
        rw [show (D+1)+2*(B+1)+3*c = D+2*B+3*(c+1) from by ring,
            show E+2*(B+1)+c = (E+1)+2*B+(c+1) from by ring]
        exact stepStar_trans (step_stepStar hR2) h

/-! ## Canonical → canonical macros -/

/-- Shallow round, `e = 1`. -/
theorem macroSh1 : ∀ d, ((0,0,0,d,1):Q) [fm]⊢⁺ (0,0,0,d+6,2) := by
  intro d
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,0,d,1):Q) [fm]⊢* (1,0,0,d,0) := by have := r4B0 1 0 d; simpa using this
  have h2 : ((1,0,0,d,0):Q) [fm]⊢ (0,0,2,d,0) := by rcases d with _|d <;> rfl
  have h3 : ((0,0,2,d,0):Q) [fm]⊢* (0,0,0,d+6,2) := by
    have h := tail (2*0+2) 0 2 d 0 (by omega) (by omega)
    rw [show d+2*0+3*2 = d+6 from by ring, show (0:ℕ)+2*0+2 = 2 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans (step_stepStar h2) h3)

/-- Shallow round, `e = 2`. -/
theorem macroSh2 : ∀ d, ((0,0,0,d,2):Q) [fm]⊢⁺ (0,0,0,d+7,5) := by
  intro d
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,0,d,2):Q) [fm]⊢* (2,0,0,d,0) := by have := r4B0 2 0 d; simpa using this
  have h2 : ((2,0,0,d,0):Q) [fm]⊢ (1,0,2,d,0) := by rcases d with _|d <;> rfl
  have h3 : ((1,0,2,d,0):Q) [fm]⊢ (0,2,1,d,0) := by rfl
  have h4 : ((0,2,1,d,0):Q) [fm]⊢* (0,0,0,d+7,5) := by
    have h := tail (2*2+1) 2 1 d 0 (by omega) (by omega)
    rw [show d+2*2+3*1 = d+7 from by ring, show (0:ℕ)+2*2+1 = 5 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans (step_stepStar h2) (stepStar_trans (step_stepStar h3) h4))

/-- Shallow round, `e = f+3 ≤ d+2` (`d = f+1+g`). -/
theorem macroSh3 : ∀ f g, ((0,0,0,f+1+g,f+3):Q) [fm]⊢⁺ (0,0,0,2*f+g+9,3*f+8) := by
  intro f g
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,0,f+1+g,f+3):Q) [fm]⊢* (f+3,0,0,f+1+g,0) := by
    have := r4B0 (f+3) 0 (f+1+g); simpa using this
  have h2 : ((f+3,0,0,f+1+g,0):Q) [fm]⊢* (f,4,0,f+1+g,0) := open3 f (f+1+g)
  have h3 : ((f,4,0,f+1+g,0):Q) [fm]⊢* (0,4+f,0,1+g,f) := by
    have h := pair2 f 0 3 (1+g) 0
    rw [show (0:ℕ)+f = f from by ring, show (1+g)+f = f+1+g from by ring,
        show (3:ℕ)+1+f = 4+f from by ring] at h
    exact h
  have h4 : ((0,4+f,0,1+g,f):Q) [fm]⊢* (0,0,0,2*f+g+9,3*f+8) := by
    have h := tail (2*(4+f)+0) (4+f) 0 (1+g) f (by omega) (by omega)
    rw [show (1+g)+2*(4+f)+3*0 = 2*f+g+9 from by ring,
        show f+2*(4+f)+0 = 3*f+8 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))

/-- Deep round, `e = 3m+5 > d+2`. -/
theorem macroDeep : ∀ d m, 1 ≤ d → d ≤ 3*m+2 →
    ((0,0,0,d,3*m+5):Q) [fm]⊢⁺ (0,0,0, 2*d+8*m+15, 2*d+8*m+13) := by
  intro d m hd hdm
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  obtain ⟨s, hs⟩ : ∃ s, 3*m+2 = d + s := ⟨3*m+2-d, by omega⟩
  have h1 : ((0,0,0,d,3*m+5):Q) [fm]⊢* (3*m+5,0,0,d,0) := by
    have := r4B0 (3*m+5) 0 d; simpa using this
  have h2 : ((3*m+5,0,0,d,0):Q) [fm]⊢* (3*m+2,4,0,d,0) := by
    have h := open3 (3*m+2) d
    rw [show (3*m+2)+3 = 3*m+5 from by ring] at h
    exact h
  have h3 : ((3*m+2,4,0,d,0):Q) [fm]⊢* (s,4+d,0,0,d) := by
    have h := pair2 d s 3 0 0
    rw [show s+d = 3*m+2 from by omega, show (0:ℕ)+d = d from by ring] at h
    exact h
  have h4 : ((s,4+d,0,0,d):Q) [fm]⊢* (3*m+2,4+d,0,0,0) := by
    have h := r4D0 d s (4+d)
    rw [show s+d = 3*m+2 from by omega] at h
    exact h
  have h5 : ((3*m+2,4+d,0,0,0):Q) [fm]⊢* (0,(4+d)+4*m+2,1,0,0) := odo m (4+d)
  have h6 : ((0,(4+d)+4*m+2,1,0,0):Q) [fm]⊢* (0,0,0, 2*d+8*m+15, 2*d+8*m+13) := by
    have h := tail (2*((4+d)+4*m+2)+1) ((4+d)+4*m+2) 1 0 0 (by omega) (by omega)
    rw [show (0:ℕ)+2*((4+d)+4*m+2)+3*1 = 2*d+8*m+15 from by ring,
        show (0:ℕ)+2*((4+d)+4*m+2)+1 = 2*d+8*m+13 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

/-! ## Invariant and main theorem -/

def P (q : Q) : Prop :=
  ∃ d e, q = ((0,0,0,d,e):Q) ∧ 1 ≤ d ∧ 1 ≤ e ∧ (e ≤ d+2 ∨ e % 3 = 2)

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨d, e, rfl, hd, he, hP⟩ := hq
  by_cases hsh : e ≤ d+2
  · rcases e with _ | e
    · omega
    · rcases e with _ | e
      · exact ⟨_, ⟨d+6, 2, rfl, by omega, by omega, by omega⟩, macroSh1 d⟩
      · rcases e with _ | e
        · exact ⟨_, ⟨d+7, 5, rfl, by omega, by omega, by omega⟩, macroSh2 d⟩
        · obtain ⟨g, rfl⟩ : ∃ g, d = e+1+g := ⟨d-(e+1), by omega⟩
          exact ⟨_, ⟨2*e+g+9, 3*e+8, rfl, by omega, by omega, by omega⟩, macroSh3 e g⟩
  · have hmod : e % 3 = 2 := by rcases hP with h | h <;> omega
    obtain ⟨m, rfl⟩ : ∃ m, e = 3*m+5 := ⟨(e-5)/3, by omega⟩
    exact ⟨_, ⟨2*d+8*m+15, 2*d+8*m+13, rfl, by omega, by omega, by omega⟩,
      macroDeep d m (by omega) (by omega)⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,0,6,2)) (by execute fm 3)
  exact progress_nonhalt P progress ⟨6, 2, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_631
