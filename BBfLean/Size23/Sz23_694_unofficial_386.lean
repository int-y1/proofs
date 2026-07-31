import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #386: [5/6, 392/55, 1001/2, 3/7, 5/13]

Vector representation:
```
-1 -1  1  0  0  0
 3  0 -1  2 -1  0
-1  0  0  1  1  1
 0  1  0 -1  0  0
 0  0  1  0  0 -1
```

This Fractran program doesn't halt.

The orbit visits canonical states `(0,0,0,d,e,f)` and, on the reachable orbit,
the registers satisfy `1 ≤ e ≤ d`, `d + 1 ≤ 3e` and `1 ≤ f`. From such a state the
machine performs a fixed macro: `R4` transfers `d` into `b`, `R5` opens register `c`,
then an interleaved drain (each round `R2` followed by three `R1`s) empties `b` and `e`
together, an `R3,R2` chain drains the accumulated `c`, and a final `R3` chain drains
`a`. The net effect is the clean affine advance
`(d,e,f) ↦ (4d+5, d+e+2, f+2d+2)`, which preserves all four reachability
inequalities and grows `d` by a factor of `4` each round. Since the size register `d`
increases without bound and the macro is total on the reachable family, the machine
runs forever.

Author: Claude
Tokens used: 201228
-/

namespace Sz23_694_unofficial_386

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c+1, d, e+1, f⟩ => some ⟨a+3, b, c, d+2, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+1, e+1, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c+1, d, e, f⟩
  | _ => none

/-! ## Endpoint-rewriting helpers -/

theorem sEq {c₁ c₂ c₂' : Q} (h : c₁ [fm]⊢* c₂) (he : c₂ = c₂') : c₁ [fm]⊢* c₂' := by
  subst he; exact h

theorem sEq2 {c₁ c₁' c₂ c₂' : Q} (h : c₁ [fm]⊢* c₂) (h1 : c₁' = c₁) (h2 : c₂ = c₂') :
    c₁' [fm]⊢* c₂' := by subst h1; subst h2; exact h

theorem qeq {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℕ}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) (h₅ : a₅ = b₅) (h₆ : a₆ = b₆) :
    (⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ : Q) = ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := by
  subst h₁ h₂ h₃ h₄ h₅ h₆; rfl

/-! ## Atomic step lemmas -/

theorem R1step (a b c d e f : ℕ) : (⟨a+1, b+1, c, d, e, f⟩ : Q) [fm]⊢ ⟨a, b, c+1, d, e, f⟩ := rfl

theorem R2a0 (b c d e f : ℕ) : (⟨0, b, c+1, d, e+1, f⟩ : Q) [fm]⊢ ⟨3, b, c, d+2, e, f⟩ := rfl

theorem R2b0 (a c d e f : ℕ) : (⟨a, 0, c+1, d, e+1, f⟩ : Q) [fm]⊢ ⟨a+3, 0, c, d+2, e, f⟩ := by
  rcases a with _ | a <;> rfl

theorem R3c0 (a d e f : ℕ) : (⟨a+1, 0, 0, d, e, f⟩ : Q) [fm]⊢ ⟨a, 0, 0, d+1, e+1, f+1⟩ := rfl

theorem R3e0 (a c d f : ℕ) : (⟨a+1, 0, c, d, 0, f⟩ : Q) [fm]⊢ ⟨a, 0, c, d+1, 1, f+1⟩ := by
  rcases c with _ | c <;> rfl

theorem R4step (b d e f : ℕ) : (⟨0, b, 0, d+1, e, f⟩ : Q) [fm]⊢ ⟨0, b+1, 0, d, e, f⟩ := rfl

theorem R5step (b e f : ℕ) : (⟨0, b, 0, 0, e, f+1⟩ : Q) [fm]⊢ ⟨0, b, 1, 0, e, f⟩ := rfl

/-! ## Phase lemmas -/

/-- Phase A: `R4` moves all of `d` into `b`. -/
theorem phaseA : ∀ D b e f, (⟨0, b, 0, D, e, f⟩ : Q) [fm]⊢* ⟨0, b+D, 0, 0, e, f⟩ := by
  intro D; induction D with
  | zero => intro b e f; exists 0
  | succ D ih =>
    intro b e f
    have s1 : (⟨0, b, 0, D+1, e, f⟩ : Q) [fm]⊢ ⟨0, b+1, 0, D, e, f⟩ := R4step b D e f
    have s2 : (⟨0, b+1, 0, D, e, f⟩ : Q) [fm]⊢* ⟨0, (b+1)+D, 0, 0, e, f⟩ := ih (b+1) e f
    exact sEq (stepStar_trans (step_stepStar s1) s2) (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Trailing `R2` chain (fired after `b` is exhausted): drains `e` into `a` (`+3`) and
`d` (`+2`). -/
theorem trailR2 : ∀ E a c D f, (⟨a, 0, c+E, D, E, f⟩ : Q) [fm]⊢* ⟨a+3*E, 0, c, D+2*E, 0, f⟩ := by
  intro E; induction E with
  | zero => intro a c D f; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ E ih =>
    intro a c D f
    have s1 : (⟨a, 0, c+(E+1), D, E+1, f⟩ : Q) [fm]⊢ ⟨a+3, 0, c+E, D+2, E, f⟩ := R2b0 a (c+E) D E f
    have s2 : (⟨a+3, 0, c+E, D+2, E, f⟩ : Q) [fm]⊢* ⟨(a+3)+3*E, 0, c, (D+2)+2*E, 0, f⟩ :=
      ih (a+3) c (D+2) f
    exact sEq (stepStar_trans (step_stepStar s1) s2) (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Loop 1: the interleaved `R2`,`R1`,`R1`,`R1` drain empties `b` and `e` together. -/
theorem masterLoop1 : ∀ b c D E f, 1 ≤ c → b ≤ 3*E → E ≤ b + c →
    (⟨0, b, c, D, E, f⟩ : Q) [fm]⊢* ⟨3*E - b, 0, c + b - E, D + 2*E, 0, f⟩ := by
  intro b
  induction' b using Nat.strongRecOn with b IH
  intro c D E f hc hb hE
  rcases b with _ | _ | _ | b
  · -- b = 0
    have := trailR2 E 0 (c - E) D f
    exact sEq2 this (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · -- b = 1
    obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    obtain ⟨cc, rfl⟩ : ∃ cc, c = cc + 1 := ⟨c - 1, by omega⟩
    have s1 : (⟨0, 1, cc+1, D, E+1, f⟩ : Q) [fm]⊢ ⟨3, 1, cc, D+2, E, f⟩ := R2a0 1 cc D E f
    have s2 : (⟨3, 1, cc, D+2, E, f⟩ : Q) [fm]⊢ ⟨2, 0, cc+1, D+2, E, f⟩ := R1step 2 0 cc (D+2) E f
    have s3 : (⟨2, 0, cc+1, D+2, E, f⟩ : Q) [fm]⊢* ⟨2+3*E, 0, cc+1-E, (D+2)+2*E, 0, f⟩ :=
      sEq2 (trailR2 E 2 (cc+1-E) (D+2) f)
        (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    exact sEq (stepStar_trans (step_stepStar s1) (stepStar_trans (step_stepStar s2) s3))
      (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · -- b = 2
    obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    obtain ⟨cc, rfl⟩ : ∃ cc, c = cc + 1 := ⟨c - 1, by omega⟩
    have s1 : (⟨0, 2, cc+1, D, E+1, f⟩ : Q) [fm]⊢ ⟨3, 2, cc, D+2, E, f⟩ := R2a0 2 cc D E f
    have s2 : (⟨3, 2, cc, D+2, E, f⟩ : Q) [fm]⊢ ⟨2, 1, cc+1, D+2, E, f⟩ := R1step 2 1 cc (D+2) E f
    have s3 : (⟨2, 1, cc+1, D+2, E, f⟩ : Q) [fm]⊢ ⟨1, 0, cc+2, D+2, E, f⟩ := R1step 1 0 (cc+1) (D+2) E f
    have s4 : (⟨1, 0, cc+2, D+2, E, f⟩ : Q) [fm]⊢* ⟨1+3*E, 0, cc+2-E, (D+2)+2*E, 0, f⟩ :=
      sEq2 (trailR2 E 1 (cc+2-E) (D+2) f)
        (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl
    exact sEq (stepStar_trans (step_stepStar s1) (stepStar_trans (step_stepStar s2)
        (stepStar_trans (step_stepStar s3) s4))) (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · -- b = b + 3
    obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    obtain ⟨cc, rfl⟩ : ∃ cc, c = cc + 1 := ⟨c - 1, by omega⟩
    have s1 : (⟨0, b+3, cc+1, D, E+1, f⟩ : Q) [fm]⊢ ⟨3, b+3, cc, D+2, E, f⟩ := R2a0 (b+3) cc D E f
    have s2 : (⟨3, b+3, cc, D+2, E, f⟩ : Q) [fm]⊢ ⟨2, b+2, cc+1, D+2, E, f⟩ :=
      R1step 2 (b+2) cc (D+2) E f
    have s3 : (⟨2, b+2, cc+1, D+2, E, f⟩ : Q) [fm]⊢ ⟨1, b+1, cc+2, D+2, E, f⟩ :=
      R1step 1 (b+1) (cc+1) (D+2) E f
    have s4 : (⟨1, b+1, cc+2, D+2, E, f⟩ : Q) [fm]⊢ ⟨0, b, cc+3, D+2, E, f⟩ :=
      R1step 0 b (cc+2) (D+2) E f
    have s5 : (⟨0, b, cc+3, D+2, E, f⟩ : Q) [fm]⊢* ⟨3*E - b, 0, (cc+3) + b - E, (D+2) + 2*E, 0, f⟩ :=
      IH b (by omega) (cc+3) (D+2) E f (by omega) (by omega) (by omega)
    exact sEq (stepStar_trans (step_stepStar s1) (stepStar_trans (step_stepStar s2)
        (stepStar_trans (step_stepStar s3) (stepStar_trans (step_stepStar s4) s5))))
      (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Loop 2: `R3`,`R2` pairs drain the accumulated `c` into `a` (`+2`) and `d` (`+3`). -/
theorem loop2 : ∀ C a D f, (⟨a+1, 0, C, D, 0, f⟩ : Q) [fm]⊢* ⟨a+1+2*C, 0, 0, D+3*C, 0, f+C⟩ := by
  intro C; induction C with
  | zero => intro a D f; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ C ih =>
    intro a D f
    have s1 : (⟨a+1, 0, C+1, D, 0, f⟩ : Q) [fm]⊢ ⟨a, 0, C+1, D+1, 1, f+1⟩ := R3e0 a (C+1) D f
    have s2 : (⟨a, 0, C+1, D+1, 1, f+1⟩ : Q) [fm]⊢ ⟨a+3, 0, C, D+3, 0, f+1⟩ := R2b0 a C (D+1) 0 (f+1)
    have s3 : (⟨a+3, 0, C, D+3, 0, f+1⟩ : Q) [fm]⊢* ⟨(a+2)+1+2*C, 0, 0, (D+3)+3*C, 0, (f+1)+C⟩ :=
      ih (a+2) (D+3) (f+1)
    exact sEq (stepStar_trans (step_stepStar s1) (stepStar_trans (step_stepStar s2) s3))
      (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Phase D: the final `R3` chain drains `a` into `d`, `e` and `f`. -/
theorem drainA : ∀ a D e f, (⟨a, 0, 0, D, e, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+a, e+a, f+a⟩ := by
  intro a; induction a with
  | zero => intro D e f; exists 0
  | succ a ih =>
    intro D e f
    have s1 : (⟨a+1, 0, 0, D, e, f⟩ : Q) [fm]⊢ ⟨a, 0, 0, D+1, e+1, f+1⟩ := R3c0 a D e f
    have s2 : (⟨a, 0, 0, D+1, e+1, f+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, (D+1)+a, (e+1)+a, (f+1)+a⟩ :=
      ih (D+1) (e+1) (f+1)
    exact sEq (stepStar_trans (step_stepStar s1) s2) (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-! ## The canonical macro-step and non-halting -/

/-- The canonical advance `(d,e,f) ↦ (4d+5, d+e+2, f+2d+2)`. -/
theorem macroStep : ∀ d e f, 1 ≤ e → e ≤ d → d + 1 ≤ 3 * e → 1 ≤ f →
    (⟨0, 0, 0, d, e, f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*d+5, d+e+2, f+2*d+2⟩ := by
  intro d e f he hde hd3 hf
  obtain ⟨g, rfl⟩ : ∃ g, d = e + g := ⟨d - e, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hA : (⟨0, 0, 0, e+g, e, f+1⟩ : Q) [fm]⊢* ⟨0, e+g, 0, 0, e, f+1⟩ := by
    have := phaseA (e+g) 0 e (f+1)
    exact sEq2 this (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hR5 : (⟨0, e+g, 0, 0, e, f+1⟩ : Q) [fm]⊢ ⟨0, e+g, 1, 0, e, f⟩ := R5step (e+g) e f
  have hL1 : (⟨0, e+g, 1, 0, e, f⟩ : Q) [fm]⊢* ⟨2*e-g, 0, 1+g, 2*e, 0, f⟩ := by
    have := masterLoop1 (e+g) 1 0 e f (by omega) (by omega) (by omega)
    exact sEq2 this (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hL2 : (⟨2*e-g, 0, 1+g, 2*e, 0, f⟩ : Q) [fm]⊢* ⟨2*e+g+2, 0, 0, 2*e+3*g+3, 0, f+1+g⟩ := by
    have := loop2 (1+g) (2*e-g-1) (2*e) f
    exact sEq2 this (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hD : (⟨2*e+g+2, 0, 0, 2*e+3*g+3, 0, f+1+g⟩ : Q) [fm]⊢*
      ⟨0, 0, 0, 4*(e+g)+5, (e+g)+e+2, (f+1)+2*(e+g)+2⟩ := by
    have := drainA (2*e+g+2) (2*e+3*g+3) 0 (f+1+g)
    exact sEq2 this (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  exact stepStar_stepPlus_stepPlus hA
    (step_stepStar_stepPlus hR5 (stepStar_trans hL1 (stepStar_trans hL2 hD)))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 1, 1, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt
    (fun q ↦ ∃ d e f, q = (⟨0, 0, 0, d, e, f⟩ : Q) ∧ 1 ≤ e ∧ e ≤ d ∧ d + 1 ≤ 3 * e ∧ 1 ≤ f)
  · rintro q ⟨d, e, f, rfl, he, hde, hd3, hf⟩
    exact ⟨⟨0, 0, 0, 4*d+5, d+e+2, f+2*d+2⟩,
      ⟨4*d+5, d+e+2, f+2*d+2, rfl, by omega, by omega, by omega, by omega⟩,
      macroStep d e f he hde hd3 hf⟩
  · exact ⟨1, 1, 1, rfl, by omega, by omega, by omega, by omega⟩

end Sz23_694_unofficial_386
