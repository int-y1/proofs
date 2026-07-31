import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #670: [9/35, 2662/5, 10/33, 7/2, 25/7]

Vector representation:
```
 0  2 -1 -1  0
 1  0 -1  0  3
 1 -1  1  0 -1
-1  0  0  1  0
 0  0  2 -1  0
```

This Fractran program doesn't halt. It is machine #662 with fractions `2662/5` and `10/33`
swapped in priority order, i.e. the same five rules but with the `c`-rule (`R2c`) given
higher priority than the `b`-rule (`R3b`). As total functions the two machines agree except
on states with `b,c,e ≥ 1`, which occur only inside the drain phase; consequently the
canonical family, the affine map, and the invariant `P` are *identical* to #662, and only the
drain lemma (plus the macros built on it) had to be re-derived. The reachable orbit passes
through canonical states `(a,0,0,0,e)` with `a,e ≥ 1`, where `a` is a small counter and `e`
the growing size register. Each round drains `a` into the size register (`R4`), opens with
`R5,R1,R1`, runs interleaved `R3b/R1` pairs that shift the size register while growing `b`,
then drains `b` back into `a` and `e` through `R3b/R2c` pairs. In the clean regime (`a ≤ e+2`)
the round is affine; deep states (`a > e+2`, forced to `a ≡ 2 mod 3`) run a base-3 odometer
and return to a shallow state. The invariant `P = (a,0,0,0,e)` with `a,e ≥ 1` and
`(a ≤ e+2 ∨ a ≡ 2 mod 3)` is closed under one round and contains the orbit; only the 4-step
bootstrap `(1,0,0,0,0) ⊢* (2,0,0,0,6)` is needed.

Author: Claude (Opus 4.8)
Tokens used: 95838
-/

namespace Sz23_694_unofficial_670

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+3⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Rule `R4` chain with `b = c = 0`: moves `a` into the 4th register. -/
theorem r4B0 : ∀ e a d, ((e,0,0,a,d):Q) [fm]⊢* (0,0,0,a+e,d) := by
  intro e; induction' e with e ih <;> intro a d
  · simp only [Nat.add_zero]; finish
  · have hstep : ((e+1,0,0,a,d):Q) [fm]⊢ (e,0,0,a+1,d) := by
      rcases a with _|a <;> rcases d with _|d <;> rfl
    have h := ih (a+1) d
    rw [show (a+1)+e = a+(e+1) from by ring] at h
    exact stepStar_trans (step_stepStar hstep) h

/-- Rule `R4` chain with `c = 0`, `e = 0`: moves `a` into the 4th register (any `b`). -/
theorem r4D0 : ∀ e a b, ((e,b,0,a,0):Q) [fm]⊢* (0,b,0,a+e,0) := by
  intro e; induction' e with e ih <;> intro a b
  · simp only [Nat.add_zero]; finish
  · have hstep : ((e+1,b,0,a,0):Q) [fm]⊢ (e,b,0,a+1,0) := by
      rcases a with _|a <;> rcases b with _|b <;> rfl
    have h := ih (a+1) b
    rw [show (a+1)+e = a+(e+1) from by ring] at h
    exact stepStar_trans (step_stepStar hstep) h

/-- Opening `R5,R1,R1` block. -/
theorem open3 : ∀ a d, ((0,0,0,a+3,d):Q) [fm]⊢* (0,4,0,a,d) := by
  intro a d
  have h1 : ((0,0,0,a+3,d):Q) [fm]⊢ (0,0,2,a+2,d) := by rcases d with _|d <;> rfl
  have h2 : ((0,0,2,a+2,d):Q) [fm]⊢ (0,2,1,a+1,d) := by rfl
  have h3 : ((0,2,1,a+1,d):Q) [fm]⊢ (0,4,0,a,d) := by rfl
  exact stepStar_trans (step_stepStar h1) (stepStar_trans (step_stepStar h2) (step_stepStar h3))

/-- Interleaved `R3b,R1` pairs: transfer `k` from the 4th and 5th registers, growing `b`
and the counter `a` (all states have `c = 0` at the `b`-rule, so priority is irrelevant). -/
theorem pair2 : ∀ k A B d ec, (( ec, B+1, 0,A+k, d+k):Q) [fm]⊢* ( ec+k, B+1+k, 0,A, d) := by
  intro k; induction' k with k ih <;> intro A B d ec
  · simp only [Nat.add_zero]; finish
  · rw [show A+(k+1) = (A+k)+1 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    have hR3b : (( ec, B+1, 0,(A+k)+1, (d+k)+1):Q) [fm]⊢ ( ec+1, B, 1,(A+k)+1, d+k) := by rfl
    have hR1 : (( ec+1, B, 1,(A+k)+1, d+k):Q) [fm]⊢ ( ec+1, B+2, 0,A+k, d+k) := by rfl
    have h := ih A (B+1) d (ec+1)
    rw [show (B+1)+1+k = B+1+(k+1) from by ring, show (ec+1)+k = ec+(k+1) from by ring] at h
    exact stepStar_trans (step_stepStar hR3b) (stepStar_trans (step_stepStar hR1) h)

/-- Base-3 odometer on the 4th register: `R5,R1,R1` block repeated (`e = 0` blocks the
`b`-rule throughout). -/
theorem odo : ∀ q b, (( 0, b, 0,3*q+2, 0):Q) [fm]⊢* ( 0, b+4*q+2, 1,0, 0) := by
  intro q; induction' q with q ih <;> intro b
  · have hR5 : (( 0, b, 0,3*0+2, 0):Q) [fm]⊢ ( 0, b, 2,1, 0) := by rcases b with _|b <;> rfl
    have hR1 : (( 0, b, 2,1, 0):Q) [fm]⊢ ( 0, b+2, 1,0, 0) := by rfl
    rw [show b+4*0+2 = b+2 from by ring]
    exact stepStar_trans (step_stepStar hR5) (step_stepStar hR1)
  · rw [show 3*(q+1)+2 = (3*q+2)+3 from by ring]
    have hR5 : (( 0, b, 0,(3*q+2)+3, 0):Q) [fm]⊢ ( 0, b, 2,(3*q+2)+2, 0) := by
      rcases b with _|b <;> rfl
    have hR1a : (( 0, b, 2,(3*q+2)+2, 0):Q) [fm]⊢ ( 0, b+2, 1,(3*q+2)+1, 0) := by rfl
    have hR1b : (( 0, b+2, 1,(3*q+2)+1, 0):Q) [fm]⊢ ( 0, b+4, 0,3*q+2, 0) := by rfl
    have h := ih (b+4)
    rw [show (b+4)+4*q+2 = b+4*(q+1)+2 from by ring] at h
    exact stepStar_trans (step_stepStar hR5)
      (stepStar_trans (step_stepStar hR1a) (stepStar_trans (step_stepStar hR1b) h))

/-- Drain `b` back into `a` and the counter via `R3b,R2c` pairs (this is the phase that
diverges from #662: with `d = 0` and `c ≥ 1` the `c`-rule outranks the `b`-rule). -/
theorem drain : ∀ B a f, ((a,B,0,0,f+1):Q) [fm]⊢* (a+2*B,0,0,0,f+1+2*B) := by
  intro B; induction' B with B ih <;> intro a f
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have hR3b : ((a,B+1,0,0,f+1):Q) [fm]⊢ (a+1,B,1,0,f) := by rfl
    have hR2c : ((a+1,B,1,0,f):Q) [fm]⊢ (a+2,B,0,0,f+3) := by rfl
    have h := ih (a+2) (f+2)
    rw [show (a+2)+2*B = a+2*(B+1) from by ring,
        show (f+2)+1+2*B = f+1+2*(B+1) from by ring] at h
    rw [show f+3 = (f+2)+1 from by ring] at hR2c
    exact stepStar_trans (step_stepStar hR3b) (stepStar_trans (step_stepStar hR2c) h)

/-! ## Canonical → canonical macros -/

/-- Shallow round, `a = 1`. -/
theorem macroSh1 : ∀ d, ((1,0,0,0,d):Q) [fm]⊢⁺ (2,0,0,0,d+6) := by
  intro d
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((1,0,0,0,d):Q) [fm]⊢ (0,0,0,1,d) := by rcases d with _|d <;> rfl
  have h2 : ((0,0,0,1,d):Q) [fm]⊢ (0,0,2,0,d) := by rcases d with _|d <;> rfl
  have h3 : ((0,0,2,0,d):Q) [fm]⊢ (1,0,1,0,d+3) := by rcases d with _|d <;> rfl
  have h4 : ((1,0,1,0,d+3):Q) [fm]⊢ (2,0,0,0,d+6) := by rcases d with _|d <;> rfl
  exact stepStar_trans (step_stepStar h1) (stepStar_trans (step_stepStar h2)
    (stepStar_trans (step_stepStar h3) (step_stepStar h4)))

/-- Shallow round, `a = 2`. -/
theorem macroSh2 : ∀ d, ((2,0,0,0,d):Q) [fm]⊢⁺ (5,0,0,0,d+7) := by
  intro d
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((2,0,0,0,d):Q) [fm]⊢ (1,0,0,1,d) := by rcases d with _|d <;> rfl
  have h2 : ((1,0,0,1,d):Q) [fm]⊢ (0,0,0,2,d) := by rcases d with _|d <;> rfl
  have h3 : ((0,0,0,2,d):Q) [fm]⊢ (0,0,2,1,d) := by rcases d with _|d <;> rfl
  have h4 : ((0,0,2,1,d):Q) [fm]⊢ (0,2,1,0,d) := by rcases d with _|d <;> rfl
  have h5 : ((0,2,1,0,d):Q) [fm]⊢ (1,2,0,0,d+3) := by rcases d with _|d <;> rfl
  have h6 : ((1,2,0,0,d+3):Q) [fm]⊢* (5,0,0,0,d+7) := by
    have h := drain 2 1 (d+2)
    rw [show (d+2)+1 = d+3 from by ring, show 1+2*2 = 5 from by ring,
        show (d+2)+1+2*2 = d+7 from by ring] at h
    exact h
  exact stepStar_trans (step_stepStar h1) (stepStar_trans (step_stepStar h2)
    (stepStar_trans (step_stepStar h3) (stepStar_trans (step_stepStar h4)
    (stepStar_trans (step_stepStar h5) h6))))

/-- Shallow round, `a = f+3 ≤ e+2` (`e = f+1+g`). -/
theorem macroSh3 : ∀ f g, ((f+3,0,0,0,f+1+g):Q) [fm]⊢⁺ (3*f+8,0,0,0,2*f+g+9) := by
  intro f g
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((f+3,0,0,0,f+1+g):Q) [fm]⊢* (0,0,0,f+3,f+1+g) := by
    have := r4B0 (f+3) 0 (f+1+g); simpa using this
  have h2 : ((0,0,0,f+3,f+1+g):Q) [fm]⊢* (0,4,0,f,f+1+g) := open3 f (f+1+g)
  have h3 : ((0,4,0,f,f+1+g):Q) [fm]⊢* (f,4+f,0,0,1+g) := by
    have h := pair2 f 0 3 (1+g) 0
    rw [show (0:ℕ)+f = f from by ring, show (1+g)+f = f+1+g from by ring,
        show (3:ℕ)+1+f = 4+f from by ring] at h
    exact h
  have h4 : ((f,4+f,0,0,1+g):Q) [fm]⊢* (3*f+8,0,0,0,2*f+g+9) := by
    have h := drain (4+f) f g
    rw [show g+1 = 1+g from by ring, show f+2*(4+f) = 3*f+8 from by ring,
        show (1+g)+2*(4+f) = 2*f+g+9 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))

/-- Deep round, `a = 3m+5 > e+2`. -/
theorem macroDeep : ∀ d m, 1 ≤ d → d ≤ 3*m+2 →
    ((3*m+5,0,0,0,d):Q) [fm]⊢⁺ ( 2*d+8*m+13,0,0,0, 2*d+8*m+15) := by
  intro d m hd hdm
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  obtain ⟨s, hs⟩ : ∃ s, 3*m+2 = d + s := ⟨3*m+2-d, by omega⟩
  have h1 : ((3*m+5,0,0,0,d):Q) [fm]⊢* (0,0,0,3*m+5,d) := by
    have := r4B0 (3*m+5) 0 d; simpa using this
  have h2 : ((0,0,0,3*m+5,d):Q) [fm]⊢* (0,4,0,3*m+2,d) := by
    have h := open3 (3*m+2) d
    rw [show (3*m+2)+3 = 3*m+5 from by ring] at h
    exact h
  have h3 : ((0,4,0,3*m+2,d):Q) [fm]⊢* (d,4+d,0,s,0) := by
    have h := pair2 d s 3 0 0
    rw [show s+d = 3*m+2 from by omega, show (0:ℕ)+d = d from by ring] at h
    exact h
  have h4 : ((d,4+d,0,s,0):Q) [fm]⊢* (0,4+d,0,3*m+2,0) := by
    have h := r4D0 d s (4+d)
    rw [show s+d = 3*m+2 from by omega] at h
    exact h
  have h5 : ((0,4+d,0,3*m+2,0):Q) [fm]⊢* (0,(4+d)+4*m+2,1,0,0) := odo m (4+d)
  have h6 : ((0,(4+d)+4*m+2,1,0,0):Q) [fm]⊢ (1,(4+d)+4*m+2,0,0,3) := by rfl
  have h7 : ((1,(4+d)+4*m+2,0,0,3):Q) [fm]⊢* ( 2*d+8*m+13,0,0,0, 2*d+8*m+15) := by
    have h := drain ((4+d)+4*m+2) 1 2
    rw [show (2:ℕ)+1 = 3 from by ring, show 1+2*((4+d)+4*m+2) = 2*d+8*m+13 from by ring,
        show (2+1)+2*((4+d)+4*m+2) = 2*d+8*m+15 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 (stepStar_trans (step_stepStar h6) h7)))))

/-! ## Invariant and main theorem -/

def P (q : Q) : Prop :=
  ∃ d e, q = ((e,0,0,0,d):Q) ∧ 1 ≤ d ∧ 1 ≤ e ∧ (e ≤ d+2 ∨ e % 3 = 2)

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
  apply stepStar_not_halts_not_halts (c₂ := (2,0,0,0,6)) (by execute fm 4)
  exact progress_nonhalt P progress ⟨6, 2, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_670
