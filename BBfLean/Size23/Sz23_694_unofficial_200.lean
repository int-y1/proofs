import BBfLean.FM

/-!
# sz23_694_unofficial #200: [18/35, 25/33, 49/3, 121/2, 9/11]

Vector representation:
```
 1  2 -1 -1  0
 0 -1  2  0 -1
 0 -1  0  2  0
-1  0  0  0  2
 0  2  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(A, 0, 0, D, 0)` with
registers `b`, `c`, `e` empty. Writing `A = A₀ + 2` and `D = 2·A₀ + 3 + g`, every
canonical state advances by a clean affine map
`(A, D) ↦ (4·A − 2, D + 8·A)`, i.e. `(A₀, g) ↦ (4·A₀ + 4, 2·A₀ + 8 + g)`.
Since `A` (hence `D`) strictly grows on every macro-step, the machine runs forever.

Each macro-step (`cycle`) decomposes into three phases:
* **`r4phase`** (`R4` repeated): drains `A` into `e = 2·A`, reaching `(0,0,0,D,2A)`.
* **`opening`** (`R5,R2,R1,R1`): seeds the interleaved descent, reaching `(2,5,0,D−2,2A−2)`.
* **`descent`**: a competitive drain (proven by strong induction on the measure
  `3b + 6c + d + 10e`) that carries the state to the next canonical
  `(4A−2, 0, 0, D+8A, 0)`. Throughout the descent the quantity `2b + 3c + d + 4e`
  is conserved, which pins the final `d`.

Author: Claude Opus 4.8
Tokens used: 222711
-/

namespace Sz23_694_unofficial_200

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+1, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-- `R4` repeated: with `b = c = 0`, all of `a` moves into `e`, adding `2·n`. -/
theorem r4phase : ∀ n D e, (⟨n, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, D, e + 2*n⟩ := by
  intro n
  induction' n with n ih
  · intro D e; rw [show e + 2*0 = e from by omega]; finish
  · intro D e
    step fm
    rw [show e + 2*(n+1) = (e+2) + 2*n from by omega]
    exact ih D (e+2)

/-- Opening `R5,R2,R1,R1`: seeds the descent from the drained state. -/
theorem opening : ∀ DD EE, (⟨0, 0, 0, DD+2, EE+2⟩ : Q) [fm]⊢* ⟨2, 5, 0, DD, EE⟩ := by
  intro DD EE
  step fm
  step fm
  step fm
  step fm
  finish

/-- Target of the descent: uses the conserved quantity `2b + 3c + d + 4e` for `d`. -/
def tgt (a b c d e : ℕ) : Q := ⟨a + c + 2*e, 0, 0, 2*b + 3*c + d + 4*e, 0⟩

/-- The interleaved descent (competitive drain of `d`/`e` then `c`/`b`), proven by
induction on an upper bound `M` for the measure `3b + 6c + d + 10e`. -/
theorem descent_aux : ∀ M a b c d e, 3*b + 6*c + d + 10*e ≤ M → 1 ≤ b → e + 1 ≤ 2*d + b →
    (⟨a, b, c, d, e⟩ : Q) [fm]⊢* tgt a b c d e := by
  intro M
  induction' M with M ih
  · intro a b c d e hle hb _; exfalso; omega
  intro a b c d e hle hb he
  rcases c with _ | cc
  · -- c = 0
    rcases e with _ | ee
    · -- c = 0, e = 0
      rcases b with _ | bb
      · exact absurd hb (by omega)
      · step fm
        rcases bb with _ | bbb
        · rw [show tgt a (0+1) 0 d 0 = (⟨a, 0, 0, d+2, 0⟩ : Q) from by
            unfold tgt; simp only [Prod.mk.injEq, and_true, true_and]; omega]
          finish
        · rw [show tgt a (bbb+1+1) 0 d 0 = tgt a (bbb+1) 0 (d+2) 0 from by
            unfold tgt; simp only [Prod.mk.injEq, and_true, true_and]; omega]
          exact ih a (bbb+1) 0 (d+2) 0 (by omega) (by omega) (by omega)
    · -- c = 0, e = ee+1
      rcases d with _ | dd
      · -- d = 0
        rcases b with _ | bb
        · exact absurd hb (by omega)
        · step fm
          rw [show tgt a (bb+1) 0 0 (ee+1) = tgt a bb 2 0 ee from by
            unfold tgt; simp only [Prod.mk.injEq, and_true, true_and]; omega]
          exact ih a bb 2 0 ee (by omega) (by omega) (by omega)
      · -- d = dd+1
        rcases b with _ | bb
        · exact absurd hb (by omega)
        · step fm
          step fm
          rw [show tgt a (bb+1) 0 (dd+1) (ee+1) = tgt (a+1) (bb+2) 1 dd ee from by
            unfold tgt; simp only [Prod.mk.injEq, and_true, true_and]; omega]
          exact ih (a+1) (bb+2) 1 dd ee (by omega) (by omega) (by omega)
  · -- c = cc+1
    rcases d with _ | dd
    · -- d = 0
      rcases e with _ | ee
      · -- e = 0
        rcases b with _ | bb
        · exact absurd hb (by omega)
        · step fm
          step fm
          rw [show tgt a (bb+1) (cc+1) 0 0 = tgt (a+1) (bb+2) cc 1 0 from by
            unfold tgt; simp only [Prod.mk.injEq, and_true, true_and]; omega]
          exact ih (a+1) (bb+2) cc 1 0 (by omega) (by omega) (by omega)
      · -- e = ee+1
        rcases b with _ | bb
        · exact absurd hb (by omega)
        · step fm
          rw [show tgt a (bb+1) (cc+1) 0 (ee+1) = tgt a bb (cc+3) 0 ee from by
            unfold tgt; simp only [Prod.mk.injEq, and_true, true_and]; omega]
          exact ih a bb (cc+3) 0 ee (by omega) (by omega) (by omega)
    · -- d = dd+1
      step fm
      rw [show tgt a b (cc+1) (dd+1) e = tgt (a+1) (b+2) cc dd e from by
        unfold tgt; simp only [Prod.mk.injEq, and_true, true_and]; omega]
      exact ih (a+1) (b+2) cc dd e (by omega) (by omega) (by omega)

/-- The interleaved descent from any `b ≥ 1` state in the clean zone. -/
theorem descent : ∀ a b c d e, 1 ≤ b → e + 1 ≤ 2*d + b →
    (⟨a, b, c, d, e⟩ : Q) [fm]⊢* tgt a b c d e :=
  fun a b c d e hb he => descent_aux (3*b + 6*c + d + 10*e) a b c d e (le_refl _) hb he

/-- The macro-step: one full canonical → canonical cycle. -/
theorem cycle : ∀ A0 g,
    (⟨A0+2, 0, 0, 2*A0+3+g, 0⟩ : Q) [fm]⊢⁺ ⟨4*A0+6, 0, 0, 10*A0+19+g, 0⟩ := by
  intro A0 g
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq, and_true, true_and] at h; omega)
  have h1 := r4phase (A0+2) (2*A0+3+g) 0
  rw [show (⟨0, 0, 0, 2*A0+3+g, 0 + 2*(A0+2)⟩ : Q) = ⟨0, 0, 0, (2*A0+1+g)+2, (2*A0+2)+2⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega] at h1
  have h2 := opening (2*A0+1+g) (2*A0+2)
  have h3 := descent 2 5 0 (2*A0+1+g) (2*A0+2) (by omega) (by omega)
  rw [show tgt 2 5 0 (2*A0+1+g) (2*A0+2) = (⟨4*A0+6, 0, 0, 10*A0+19+g, 0⟩ : Q) from by
    unfold tgt; simp only [Prod.mk.injEq, and_true, true_and]; omega] at h3
  exact stepStar_trans h1 (stepStar_trans h2 h3)

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  have boot : (c₀ : Q) [fm]⊢* ⟨2, 0, 0, 8, 0⟩ := by unfold c₀; execute fm 10
  apply stepStar_not_halts_not_halts boot
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨p.1+2, 0, 0, 2*p.1+3+p.2, 0⟩ : Q)) (0, 5)
  rintro ⟨A0, g⟩
  refine ⟨(4*A0+4, 2*A0+8+g), ?_⟩
  show (⟨A0+2, 0, 0, 2*A0+3+g, 0⟩ : Q) [fm]⊢⁺
    ⟨(4*A0+4)+2, 0, 0, 2*(4*A0+4)+3+(2*A0+8+g), 0⟩
  rw [show (4*A0+4)+2 = 4*A0+6 from by omega,
      show 2*(4*A0+4)+3+(2*A0+8+g) = 10*A0+19+g from by omega]
  exact cycle A0 g
