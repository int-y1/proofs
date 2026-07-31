import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #444: [63/10, 28/33, 143/2, 5/7, 21/13]

Vector representation:
```
-1  2 -1  1  0  0
 2 -1  0  1 -1  0
-1  0  0  0  1  1
 0  0  1 -1  0  0
 0  1  0  1  0 -1
```

This Fractran program doesn't halt.

The orbit settles into the canonical family `C(D,g) = (0,0,0,2·D,D+1,g+1)`, first
reached at `(0,0,0,0,1,1) = C(0,0)`. From `C(D,g)` a single macro-step returns to the
family at `C(3·D+1, g+6·D+1)`, i.e. `d ↦ 3·d+2`, `e ↦ 3·e-1`, `f ↦ 3·f+(4n-1)`, with
the invariant `e = d/2 + 1` preserved throughout. The macro decomposes into: Phase A
(`R4` drains `d` into `c`), one `R5` step, Phase C (super-rounds `R2,R1,R1` that shrink
`c` by 2 while growing `b` and `d`), one `R2` step, Phase E (`R3,R2` pairs draining `b`),
and Phase F (`R3` draining `a` into `e` and `f`). Since `d` strictly grows on every
macro-step and never collapses, the machine runs forever.

Author: Claude
Tokens used: 95019
-/

namespace Sz23_694_unofficial_444

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e, f⟩ => some ⟨a, b+2, c, d+1, e, f⟩
  | ⟨a, b+1, c, d, e+1, f⟩ => some ⟨a+2, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d, e+1, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d+1, e, f⟩
  | _ => none

/-- Phase A: with `a = b = 0`, rule `R4` drains all of `d` into `c`. -/
theorem phaseA : ∀ n c e f, (⟨0, 0, c, n, e, f⟩ : Q) [fm]⊢* ⟨0, 0, c+n, 0, e, f⟩ := by
  intro n; induction n with
  | zero => intro c e f; rw [Nat.add_zero]; finish
  | succ n ih =>
    intro c e f
    step fm
    apply stepStar_trans (ih (c+1) e f)
    rw [show c+1+n = c+(n+1) from by ring]; finish

/-- Phase C: super-round `R2,R1,R1` removes 2 from `c`, adds 3 to `b` and `d`, and
removes 1 from `e`; iterated `k` times it clears `2·k` of `c`. -/
theorem phaseC : ∀ k b d e f,
    (⟨0, b+1, 2*k, d, e+k, f⟩ : Q) [fm]⊢* ⟨0, b+1+3*k, 0, d+3*k, e, f⟩ := by
  intro k; induction k with
  | zero =>
    intro b d e f
    rw [show b+1+3*0 = b+1 from by ring, show d+3*0 = d from by ring,
        show e+0 = e from by ring, show 2*0 = 0 from by ring]
    finish
  | succ k ih =>
    intro b d e f
    rw [show 2*(k+1) = (2*k+1)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+3) (d+3) e f)
    rw [show (b+3)+1+3*k = b+1+3*(k+1) from by ring,
        show (d+3)+3*k = d+3*(k+1) from by ring]
    finish

/-- Phase E: `R3,R2` pairs drain register `b` (`k` of it), pushing `a` and `d` up by
`k` and `f` up by `k`. -/
theorem phaseE : ∀ k a d f,
    (⟨a+1, k, 0, d, 0, f⟩ : Q) [fm]⊢* ⟨a+1+k, 0, 0, d+k, 0, f+k⟩ := by
  intro k; induction k with
  | zero =>
    intro a d f
    rw [show a+1+0 = a+1 from by ring, show d+0 = d from by ring, show f+0 = f from by ring]
    finish
  | succ k ih =>
    intro a d f
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) (f+1))
    rw [show (a+1)+1+k = a+1+(k+1) from by ring,
        show (d+1)+k = d+(k+1) from by ring,
        show (f+1)+k = f+(k+1) from by ring]
    finish

/-- Phase F: rule `R3` drains all of `a` into `e` and `f`. -/
theorem phaseF : ∀ a d e f, (⟨a, 0, 0, d, e, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+a, f+a⟩ := by
  intro a; induction a with
  | zero => intro d e f; rw [show e+0 = e from by ring, show f+0 = f from by ring]; finish
  | succ a ih =>
    intro d e f
    step fm
    apply stepStar_trans (ih d (e+1) (f+1))
    rw [show (e+1)+a = e+(a+1) from by ring, show (f+1)+a = f+(a+1) from by ring]
    finish

/-- The canonical→canonical macro: `C(D,g) ⊢⁺ C(3·D+1, g+6·D+1)`. -/
theorem main_trans : ∀ D g,
    (⟨0, 0, 0, 2*D, D+1, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*D+2, 3*D+2, g+6*D+2⟩ := by
  intro D g
  have pA : (⟨0, 0, 0, 2*D, D+1, g+1⟩ : Q) [fm]⊢* ⟨0, 0, 2*D, 0, D+1, g+1⟩ := by
    have h := phaseA (2*D) 0 (D+1) (g+1); rwa [Nat.zero_add] at h
  have pB : (⟨0, 0, 2*D, 0, D+1, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 1, 2*D, 1, D+1, g⟩ := by
    step fm; finish
  have pC : (⟨0, 1, 2*D, 1, D+1, g⟩ : Q) [fm]⊢* ⟨0, 1+3*D, 0, 1+3*D, 1, g⟩ := by
    have h := phaseC D 0 1 1 g
    rw [show 1+D = D+1 from by ring] at h
    exact h
  have pD : (⟨0, 1+3*D, 0, 1+3*D, 1, g⟩ : Q) [fm]⊢* ⟨2, 3*D, 0, 3*D+2, 0, g⟩ := by
    rw [show 1+3*D = 3*D+1 from by ring]
    step fm; finish
  have pE : (⟨2, 3*D, 0, 3*D+2, 0, g⟩ : Q) [fm]⊢* ⟨2+3*D, 0, 0, 6*D+2, 0, g+3*D⟩ := by
    have h := phaseE (3*D) 1 (3*D+2) g
    rw [show 1+1+3*D = 2+3*D from by ring, show 3*D+2+3*D = 6*D+2 from by ring] at h
    exact h
  have pF : (⟨2+3*D, 0, 0, 6*D+2, 0, g+3*D⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*D+2, 3*D+2, g+6*D+2⟩ := by
    have h := phaseF (2+3*D) (6*D+2) 0 (g+3*D)
    rw [show 0+(2+3*D) = 3*D+2 from by ring, show (g+3*D)+(2+3*D) = g+6*D+2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus pA
    (stepPlus_stepStar_stepPlus pB
      (stepStar_trans pC (stepStar_trans pD (stepStar_trans pE pF))))

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 0, 0, 1, 1⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
      (fun ⟨D, g⟩ ↦ ⟨0, 0, 0, 2*D, D+1, g+1⟩) (0, 0)
    intro ⟨D, g⟩
    refine ⟨(3*D+1, g+6*D+1), ?_⟩
    show (⟨0, 0, 0, 2*D, D+1, g+1⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 2*(3*D+1), (3*D+1)+1, (g+6*D+1)+1⟩
    rw [show 2*(3*D+1) = 6*D+2 from by ring,
        show (3*D+1)+1 = 3*D+2 from by ring,
        show (g+6*D+1)+1 = g+6*D+2 from by ring]
    exact main_trans D g
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 0, 1, 1⟩) (by execute fm 1) key

end Sz23_694_unofficial_444
