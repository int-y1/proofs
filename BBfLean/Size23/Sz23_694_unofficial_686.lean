import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #686: [99/35, 25/39, 14/3, 13/11, 363/2]

Vector representation:
```
 0  2 -1 -1  1  0
 0 -1  2  0  0 -1
 1 -1  0  1  0  0
 0  0  0  0 -1  1
-1  1  0  0  2  0
```

This Fractran program doesn't halt.

Starting from `(1,0,0,0,0,0)` the orbit settles, after a 2-step bootstrap, into the
canonical family `(a+1, 0, 0, d, e, 0)` (only registers `a`, `d`, `e` are nonzero).
Each macro-step first drains `e` into `f` with `R4`, opens a `b` with `R5`, and then
runs an interdependent `R1/R2/R3` drain that empties `b`, `c`, `f` back to `0` while
realising the clean affine recurrence `a ↦ a+3e`, `d ↦ d+e+1`, `e ↦ 2e+2`. The `e`
register therefore doubles every round, so both `d` and `e` grow without bound and the
machine never halts. The drain is proved by strong induction on the step measure
`10b+12c+9d+15f` (which drops by exactly one per step): two carried invariants —
`b+2d ≥ f+1` and, while `f ≥ 1`, `2b+c+3d = 3d₀+2` — rule out every stuck
configuration (the second gives `3d = 3d₀+2`, impossible mod 3). Writing the canonical
form as `(A+1, 0, 0, m+1+h, 2m+2, 0)` absorbs the side condition `e ≤ 2d`, giving a
single deterministic macro `(A,m,h) ↦ (A+6m+6, 2m+2, h+m+1)` that closes the argument.

Author: Claude
Tokens used: 184877
-/

namespace Sz23_694_unofficial_686

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e, f⟩ => some ⟨a, b+2, c, d, e+1, f⟩
  | ⟨a, b+1, c, d, e, f+1⟩ => some ⟨a, b, c+2, d, e, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d, e, f+1⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c, d, e+2, f⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- R1: `c,d ≥ 1`, moves `(1,1)` from `(c,d)` into `b+2` and `e+1`. -/
theorem s_R1 (a b c d e f : ℕ) :
    (⟨a, b, c+1, d+1, e, f⟩ : Q) [fm]⊢ ⟨a, b+2, c, d, e+1, f⟩ := rfl

/-- R2 with `c = 0` (so `R1` cannot fire): `b,f ≥ 1`, moves `1` from `f` into `c+2`. -/
theorem s_R2c0 (a b d e f : ℕ) :
    (⟨a, b+1, 0, d, e, f+1⟩ : Q) [fm]⊢ ⟨a, b, 2, d, e, f⟩ := by
  rcases d with _|d <;> rcases e with _|e <;> rfl

/-- R2 with `d = 0` (so `R1` cannot fire): `b,f ≥ 1`, moves `1` from `f` into `c+2`. -/
theorem s_R2d0 (a b c e f : ℕ) :
    (⟨a, b+1, c, 0, e, f+1⟩ : Q) [fm]⊢ ⟨a, b, c+2, 0, e, f⟩ := by
  rcases c with _|c <;> rcases e with _|e <;> rfl

/-- R3 with `c = f = 0`: drain one `b` into `a+1` and `d+1`. -/
theorem s_R3c0 (a b d e : ℕ) :
    (⟨a, b+1, 0, d, e, 0⟩ : Q) [fm]⊢ ⟨a+1, b, 0, d+1, e, 0⟩ := by
  rcases d with _|d <;> rcases e with _|e <;> rfl

/-- R3 with `d = f = 0`: drain one `b` into `a+1` and `d+1`. -/
theorem s_R3d0 (a b c e : ℕ) :
    (⟨a, b+1, c, 0, e, 0⟩ : Q) [fm]⊢ ⟨a+1, b, c, 1, e, 0⟩ := by
  rcases c with _|c <;> rcases e with _|e <;> rfl

/-- R4 (with `b = c = 0`): move one unit from `e` to `f`. -/
theorem s_R4 (a d e f : ℕ) :
    (⟨a, 0, 0, d, e+1, f⟩ : Q) [fm]⊢ ⟨a, 0, 0, d, e, f+1⟩ := by
  rcases d with _|d <;> rcases f with _|f <;> rfl

/-- R5 (with `b = c = e = 0`): open a `b` and add `2` to the `e`-slot. -/
theorem s_R5 (a d f : ℕ) :
    (⟨a+1, 0, 0, d, 0, f⟩ : Q) [fm]⊢ ⟨a, 1, 0, d, 2, f⟩ := by
  rcases d with _|d <;> rcases f with _|f <;> rfl

/-! ## Phase and drain lemmas -/

/-- R4 chain: drain register `e` into `f`. -/
theorem phase_R4 : ∀ e a d f, (⟨a, 0, 0, d, e, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0, f+e⟩ := by
  intro e; induction e with
  | zero => intro a d f; rw [Nat.add_zero]; finish
  | succ e ih =>
    intro a d f
    refine stepStar_trans (step_stepStar (s_R4 a d e f)) ?_
    rw [show f+(e+1) = (f+1)+e from by ring]
    exact ih a d (f+1)

/-- Combined `R1/R2/R3` drain, by strong induction on the step measure
`10b+12c+9d+15f` (which drops by exactly one per step). The output registers
`af,df,ef` are fixed via equality hypotheses so the recursion target is
syntactically stable. Two carried invariants exclude every stuck configuration:
`f+1 ≤ b+2d` (rules out `b=d=0`), and, while `f ≥ 1`, `2b+c+3d = 3Dp+2` (rules out
`b=c=0, f≥1`, since `3d = 3Dp+2` is impossible mod 3). -/
theorem drain : ∀ (N a b c d e f Dp af df ef : ℕ),
    10*b + 12*c + 9*d + 15*f = N →
    f + 1 ≤ b + 2*d →
    (1 ≤ f → 2*b + c + 3*d = 3*Dp + 2) →
    af = a + b + 2*c + 3*f →
    df = b + c + d + f →
    ef = c + e + 2*f →
    (⟨a, b, c, d, e, f⟩ : Q) [fm]⊢* ⟨af, 0, 0, df, ef, 0⟩ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a b c d e f Dp af df ef hN hI1 hI2 haf hdf hef
    rcases b with _|b
    · -- b = 0
      rcases c with _|c
      · -- c = 0
        rcases f with _|f
        · -- f = 0: canonical
          rw [show af = a from by omega, show df = d from by omega,
              show ef = e from by omega]
          finish
        · -- f ≥ 1: contradiction via I2 (mod 3)
          exfalso; have := hI2 (by omega); omega
      · -- c ≥ 1
        rcases d with _|d
        · -- d = 0: contradiction via I1
          exfalso; omega
        · -- d ≥ 1: R1 fires
          refine stepStar_trans (step_stepStar (s_R1 a 0 c d e f)) ?_
          exact ih (10*2 + 12*c + 9*d + 15*f) (by omega) a 2 c d (e+1) f Dp af df ef
            (by ring) (by omega) (by omega) (by omega) (by omega) (by omega)
    · -- b ≥ 1
      rcases c with _|c
      · -- c = 0
        rcases f with _|f
        · -- f = 0: R3 fires (c = 0)
          refine stepStar_trans (step_stepStar (s_R3c0 a b d e)) ?_
          exact ih (10*b + 9*(d+1)) (by omega) (a+1) b 0 (d+1) e 0 Dp af df ef
            (by ring) (by omega) (by omega) (by omega) (by omega) (by omega)
        · -- f ≥ 1: R2 fires (c = 0)
          refine stepStar_trans (step_stepStar (s_R2c0 a b d e f)) ?_
          exact ih (10*b + 12*2 + 9*d + 15*f) (by omega) a b 2 d e f Dp af df ef
            (by ring) (by omega) (by omega) (by omega) (by omega) (by omega)
      · -- c ≥ 1
        rcases d with _|d
        · -- d = 0
          rcases f with _|f
          · -- f = 0: R3 fires (d = 0)
            refine stepStar_trans (step_stepStar (s_R3d0 a b (c+1) e)) ?_
            exact ih (10*b + 12*(c+1) + 9*1) (by omega) (a+1) b (c+1) 1 e 0 Dp af df ef
              (by ring) (by omega) (by omega) (by omega) (by omega) (by omega)
          · -- f ≥ 1: R2 fires (d = 0)
            refine stepStar_trans (step_stepStar (s_R2d0 a b (c+1) e f)) ?_
            exact ih (10*b + 12*(c+3) + 15*f) (by omega) a b (c+3) 0 e f Dp af df ef
              (by ring) (by omega) (by omega) (by omega) (by omega) (by omega)
        · -- c ≥ 1, d ≥ 1: R1 fires
          refine stepStar_trans (step_stepStar (s_R1 a (b+1) c d e f)) ?_
          exact ih (10*(b+3) + 12*c + 9*d + 15*f) (by omega) a (b+3) c d (e+1) f Dp af df ef
            (by ring) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## Canonical → canonical macro -/

/-- One canonical macro-step: `(a+1,0,0,d,e,0) ⊢* (a+1+3e, 0,0, d+e+1, 2e+2, 0)`,
valid whenever `e ≤ 2d`. -/
theorem main_macro (a d e : ℕ) (he : e ≤ 2*d) :
    (⟨a+1, 0, 0, d, e, 0⟩ : Q) [fm]⊢* ⟨a+1+3*e, 0, 0, d+e+1, 2*e+2, 0⟩ := by
  have p1 := phase_R4 e (a+1) d 0
  rw [Nat.zero_add] at p1
  refine stepStar_trans p1 ?_
  refine stepStar_trans (step_stepStar (s_R5 a d e)) ?_
  exact drain (10*1 + 12*0 + 9*d + 15*e) a 1 0 d 2 e d (a+1+3*e) (d+e+1) (2*e+2)
    (by ring) (by omega) (by intro _; ring) (by ring) (by ring) (by ring)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨1, 0, 0, 1, 2, 0⟩) (by execute fm 2)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ × ℕ)
    (fun ⟨A, m, h⟩ ↦ (⟨A+1, 0, 0, m+1+h, 2*m+2, 0⟩ : Q)) (0, 0, 0)
  intro ⟨A, m, h⟩
  refine ⟨⟨A+6*m+6, 2*m+2, h+m+1⟩, ?_⟩
  show (⟨A+1, 0, 0, m+1+h, 2*m+2, 0⟩ : Q) [fm]⊢⁺
      ⟨(A+6*m+6)+1, 0, 0, (2*m+2)+1+(h+m+1), 2*(2*m+2)+2, 0⟩
  refine stepStar_stepPlus ?_ (by intro h'; simp only [Prod.mk.injEq] at h'; omega)
  rw [show (A+6*m+6)+1 = A+1+3*(2*m+2) from by ring,
      show (2*m+2)+1+(h+m+1) = (m+1+h)+(2*m+2)+1 from by ring]
  exact main_macro A (m+1+h) (2*m+2) (by omega)

end Sz23_694_unofficial_686
