import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #433: [5/6, 99/35, 7/3, 2/11, 5/7, 15/2]

Vector representation:
```
-1 -1  1  0  0
 0  2 -1 -1  1
 0 -1  0  1  0
 1  0  0  0 -1
 0  0  1 -1  0
-1  1  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the reachable orbit passes through the canonical
family `(0,0,0,d,e)` with `d` a power of two.  This machine uses the same six rules as
#415, but the `c,d`-merge rule (`R2`, `(c+1,d+1) ↦ (b+2,e+1)`) has priority over the
`b`-move rule (`R3`, `b ↦ d`), so the internal sweep differs.  Two conserved quantities
drive the dynamics: `a+c+e` is preserved by every rule except the single `R5` step that
fires each macro, so `e` grows by exactly one per macro; and `b+c+d` is preserved by
every rule except `R6`, so `d` either stays fixed or doubles.  Parameterizing
`d = 2m+2` and `e = 2m+1+f` (so `0 ≤ f ≤ 2m+1`), one macro step maps

* `(0,0,0,2m+2,2m+1+f) ⊢⁺ (0,0,0,2m+2,2m+2+f)` when `f ≤ 2m` (`e` increments), and
* `(0,0,0,2m+2,4m+2) ⊢⁺ (0,0,0,4m+4,4m+3)` when `f = 2m+1` (`d` doubles, via an extra
  `R4` drain, an `R6,R1` sweep and a final `b`-drain).

Both branches keep the state inside the family, so from the bootstrap state
`(0,0,0,2,1)` the machine runs forever: `d` runs through the powers of two while `e`
counts, and the state never reaches an all-zero (halting) configuration.

Author: Claude
Tokens used: 211094
-/

namespace Sz23_694_unofficial_433

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-! ## Rewriting helpers -/

theorem bridge {x₁ x₂ y₁ y₂ : Q} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h : x₂ [fm]⊢* y₂) : x₁ [fm]⊢* y₁ := by rw [hx, hy]; exact h

theorem bridgeStep {x₁ x₂ y₁ y₂ : Q} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h : x₂ [fm]⊢ y₂) : x₁ [fm]⊢ y₁ := by rw [hx, hy]; exact h

/-- Prove an equality of `Q`-tuples with `omega`-provable components. -/
macro "qeq" : tactic =>
  `(tactic| (refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (dsimp only; try omega)))

/-! ## Robust single-step lemmas -/

theorem sR1 : (⟨a+1,b+1,c,d,e⟩ : Q) [fm]⊢ ⟨a,b,c+1,d,e⟩ := rfl
theorem sR2cd : (⟨a,0,c+1,d+1,e⟩ : Q) [fm]⊢ ⟨a,2,c,d,e+1⟩ := by rcases a with _|a <;> rfl
theorem sR2cd0 : (⟨0,b,c+1,d+1,e⟩ : Q) [fm]⊢ ⟨0,b+2,c,d,e+1⟩ := by rcases b with _|b <;> rfl
theorem sR3_d0 : (⟨0,b+1,c,0,e⟩ : Q) [fm]⊢ ⟨0,b,c,1,e⟩ := by rcases c with _|c <;> rfl
theorem sR3_c0 : (⟨0,b+1,0,d,e⟩ : Q) [fm]⊢ ⟨0,b,0,d+1,e⟩ := by rcases d with _|d <;> rfl
theorem sR4c0 : (⟨a,0,0,d,e+1⟩ : Q) [fm]⊢ ⟨a+1,0,0,d,e⟩ := by
  rcases a with _|a <;> rcases d with _|d <;> rfl
theorem sR4d0 : (⟨a,0,c,0,e+1⟩ : Q) [fm]⊢ ⟨a+1,0,c,0,e⟩ := by
  rcases a with _|a <;> rcases c with _|c <;> rfl
theorem sR5 : (⟨a,0,0,d+1,0⟩ : Q) [fm]⊢ ⟨a,0,1,d,0⟩ := by
  rcases a with _|a <;> rcases d with _|d <;> rfl
theorem sR6 : (⟨a+1,0,c,0,0⟩ : Q) [fm]⊢ ⟨a,1,c+1,0,0⟩ := by rcases c with _|c <;> rfl

/-! ## Phase lemmas -/

/-- `R2,R1,R1` sub-round: while `a ≥ 2`, moves `a` (in pairs) and `d` into `c` and `e`. -/
theorem L1 : ∀ j a c d e, (⟨a+2*j, 0, c+1, d+j, e⟩ : Q) [fm]⊢* ⟨a, 0, c+1+j, d, e+j⟩ := by
  intro j
  induction j with
  | zero => intro a c d e; finish
  | succ j ih =>
    intro a c d e
    rw [show a+2*(j+1) = (a+2*j)+2 from by ring, show d+(j+1) = (d+j)+1 from by ring,
        show c+1+(j+1) = (c+1)+1+j from by ring, show e+(j+1) = (e+1)+j from by ring]
    apply stepStar_trans (step_stepStar (sR2cd (a := (a+2*j)+2) (c := c) (d := d+j) (e := e)))
    apply stepStar_trans (step_stepStar (sR1 (a := (a+2*j)+1) (b := 1) (c := c) (d := d+j) (e := e+1)))
    apply stepStar_trans (step_stepStar (sR1 (a := a+2*j) (b := 0) (c := c+1) (d := d+j) (e := e+1)))
    exact ih a (c+1) d (e+1)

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

/-- `R3` drain (with `c = 0`): moves `b` into `d`. -/
theorem Tdrain : ∀ b d e, (⟨0,b,0,d,e⟩ : Q) [fm]⊢* ⟨0,0,0,d+b,e⟩ := by
  intro b
  induction b with
  | zero => intro d e; finish
  | succ b ih =>
    intro d e
    apply stepStar_trans (step_stepStar (sR3_c0 (b := b) (d := d) (e := e)))
    exact bridge (by qeq)
                 (by qeq) (ih (d+1) e)

/-- `a = 0` region: `R2`/`R3` drain `c` into `b`, then `b` into `d`.  Conserves `c+e`
    (into `e`) and `b+c+d` (into `d`). -/
theorem sweep0 : ∀ c b d e, (1 ≤ b ∨ 1 ≤ d ∨ c = 0) →
    (⟨0,b,c,d,e⟩ : Q) [fm]⊢* ⟨0,0,0,b+c+d,c+e⟩ := by
  intro c
  induction c with
  | zero =>
    intro b d e _
    exact bridge (by qeq)
                 (by qeq) (Tdrain b d e)
  | succ c ih =>
    intro b d e hcond
    rcases d with _ | d
    · rcases b with _ | b
      · exfalso; rcases hcond with h | h | h <;> omega
      · apply stepStar_trans (step_stepStar (sR3_d0 (b := b) (c := c+1) (e := e)))
        apply stepStar_trans (step_stepStar (sR2cd0 (b := b) (c := c) (d := 0) (e := e)))
        exact bridge (by qeq)
                     (by qeq) (ih (b+2) 0 (e+1) (by omega))
    · apply stepStar_trans (step_stepStar (sR2cd0 (b := b) (c := c) (d := d) (e := e)))
      exact bridge (by qeq)
                   (by qeq) (ih (b+2) d (e+1) (by omega))

/-- Full sweep after `R5`: from `(a,0,c+1,d,e)` with `a+1 ≤ 2d`, land on the canonical
    state, conserving `a+c+e` (into `e`) and `b+c+d` (into `d`). -/
theorem sweepFull : ∀ a c d e, a + 1 ≤ 2*d →
    (⟨a,0,c+1,d,e⟩ : Q) [fm]⊢* ⟨0,0,0,(c+1)+d, a+(c+1)+e⟩ := by
  intro a
  induction' a using Nat.strongRecOn with a ih
  intro c d e hcond
  rcases a with _ | _ | k
  · exact bridge (by qeq)
                 (by qeq)
                 (sweep0 (c+1) 0 d e (by omega))
  · obtain ⟨d, rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
    apply stepStar_trans (step_stepStar (sR2cd (a := 1) (c := c) (d := d) (e := e)))
    apply stepStar_trans (step_stepStar (sR1 (a := 0) (b := 1) (c := c) (d := d) (e := e+1)))
    exact bridge (by qeq)
                 (by qeq)
                 (sweep0 (c+1) 1 d (e+1) (by omega))
  · obtain ⟨d, rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
    apply stepStar_trans (step_stepStar (sR2cd (a := k+2) (c := c) (d := d) (e := e)))
    apply stepStar_trans (step_stepStar (sR1 (a := k+1) (b := 1) (c := c) (d := d) (e := e+1)))
    apply stepStar_trans (step_stepStar (sR1 (a := k) (b := 0) (c := c+1) (d := d) (e := e+1)))
    exact bridge (by qeq)
                 (by qeq)
                 (ih k (by omega) (c+1) d (e+1) (by omega))

/-! ## Macro transitions -/

/-- Non-doubling macro: `e` increments by one. -/
theorem macroN : ∀ m f, f ≤ 2*m →
    (⟨0,0,0,2*m+2,2*m+1+f⟩ : Q) [fm]⊢⁺ ⟨0,0,0,2*m+2,2*m+2+f⟩ := by
  intro m f hf
  have hA : (⟨0,0,0,2*m+2,2*m+1+f⟩ : Q) [fm]⊢* ⟨2*m+1+f,0,0,2*m+2,0⟩ :=
    bridge (by qeq)
           (by qeq) (LR4c0 (2*m+1+f) 0 (2*m+2) 0)
  have hB : (⟨2*m+1+f,0,0,2*m+2,0⟩ : Q) [fm]⊢ ⟨2*m+1+f,0,1,2*m+1,0⟩ :=
    bridgeStep (by qeq)
               (by qeq) (sR5 (a := 2*m+1+f) (d := 2*m+1))
  have hC : (⟨2*m+1+f,0,1,2*m+1,0⟩ : Q) [fm]⊢* ⟨0,0,0,2*m+2,2*m+2+f⟩ :=
    bridge (by qeq)
           (by qeq) (sweepFull (2*m+1+f) 0 (2*m+1) 0 (by omega))
  exact stepStar_stepPlus_stepPlus hA (step_stepStar_stepPlus hB hC)

/-- Doubling macro: `d` doubles when `f = 2m+1`. -/
theorem macroD : ∀ m, (⟨0,0,0,2*m+2,4*m+2⟩ : Q) [fm]⊢⁺ ⟨0,0,0,4*m+4,4*m+3⟩ := by
  intro m
  have hA : (⟨0,0,0,2*m+2,4*m+2⟩ : Q) [fm]⊢* ⟨4*m+2,0,0,2*m+2,0⟩ :=
    bridge (by qeq)
           (by qeq) (LR4c0 (4*m+2) 0 (2*m+2) 0)
  have hB : (⟨4*m+2,0,0,2*m+2,0⟩ : Q) [fm]⊢ ⟨4*m+2,0,1,2*m+1,0⟩ :=
    bridgeStep (by qeq)
               (by qeq) (sR5 (a := 4*m+2) (d := 2*m+1))
  have hC1 : (⟨4*m+2,0,1,2*m+1,0⟩ : Q) [fm]⊢* ⟨0,0,2*m+2,0,2*m+1⟩ :=
    bridge (by qeq)
           (by qeq) (L1 (2*m+1) 0 0 0 0)
  have hC2 : (⟨0,0,2*m+2,0,2*m+1⟩ : Q) [fm]⊢* ⟨2*m+1,0,2*m+2,0,0⟩ :=
    bridge (by qeq)
           (by qeq) (LR4d0 (2*m+1) 0 (2*m+2) 0)
  have hC3 : (⟨2*m+1,0,2*m+2,0,0⟩ : Q) [fm]⊢* ⟨1,0,4*m+2,0,0⟩ :=
    bridge (by qeq)
           (by qeq) (LR6R1 m 1 (2*m+2))
  have hC4 : (⟨1,0,4*m+2,0,0⟩ : Q) [fm]⊢ ⟨0,1,4*m+3,0,0⟩ :=
    bridgeStep (by qeq)
               (by qeq) (sR6 (a := 0) (c := 4*m+2))
  have hC5 : (⟨0,1,4*m+3,0,0⟩ : Q) [fm]⊢* ⟨0,0,0,4*m+4,4*m+3⟩ :=
    bridge (by qeq)
           (by qeq) (sweep0 (4*m+3) 1 0 0 (by omega))
  exact stepStar_stepPlus_stepPlus hA (step_stepStar_stepPlus hB
    (stepStar_trans hC1 (stepStar_trans hC2 (stepStar_trans hC3
      (stepStar_trans (step_stepStar hC4) hC5)))))

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,0,0,2,1⟩) (by execute fm 5)
  apply progress_nonhalt (P := fun q => ∃ m f, f ≤ 2*m+1 ∧ q = ⟨0,0,0,2*m+2,2*m+1+f⟩)
  · rintro q ⟨m, f, hf, rfl⟩
    rcases Nat.lt_or_ge f (2*m+1) with h | h
    · refine ⟨⟨0,0,0,2*m+2,2*m+2+f⟩, ⟨m, f+1, by omega, ?_⟩, ?_⟩
      · qeq
      · exact macroN m f (by omega)
    · have hfe : f = 2*m+1 := by omega
      subst hfe
      refine ⟨⟨0,0,0,4*m+4,4*m+3⟩, ⟨2*m+1, 0, by omega, ?_⟩, ?_⟩
      · qeq
      · have hlhs : (⟨0,0,0,2*m+2,2*m+1+(2*m+1)⟩ : Q) = ⟨0,0,0,2*m+2,4*m+2⟩ := by
          qeq
        rw [hlhs]; exact macroD m
  · exact ⟨0, 0, by omega, rfl⟩

end Sz23_694_unofficial_433
