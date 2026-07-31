import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #687: [99/35, 275/39, 14/3, 13/11, 15/2]

Vector representation:
```
 0  2 -1 -1  1  0
 0 -1  2  0  1 -1
 1 -1  0  1  0  0
 0  0  0  0 -1  1
-1  1  1  0  0  0
```

This Fractran program doesn't halt.

## Orbit structure

From `c₀` the orbit settles into the canonical family `(a, 0, 0, d, e, 0)` (registers
`b, c, f` zero). One macro-step maps `(a, d, e) ↦ (a + 3e + 2, d + e + 2, 3e + 1)`: the
register `e` triples (plus one) while `a` and `d` grow linearly relative to `e`, so the
orbit grows without bound. The macro drains `e` into `f` (rule R4), fires R5 once, then
runs the interleaved `R1/R2/R3` grind — a base-3 process. The endpoint of that grind is
pinned by three quantities conserved across `R1, R2, R3`: `a + b + 2c + 3f`, `b + c + d + f`
and `c + e + 3f`. The grind terminates because `2b + 4c + d + 7f` strictly decreases at
every step; it lands exactly on the next canonical state (never on a dead state) thanks
to the invariants `b + c ≥ 1 ∨ f = 0` and `b + 2d ≥ f + 1`, which are preserved by the
grind and follow from the global canonical invariant `e ≤ 2d`. `progress_nonhalt` closes
the goal.

Author: Claude
Tokens used: 182619
-/

namespace Sz23_694_unofficial_687

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e, f⟩ => some ⟨a, b+2, c, d, e+1, f⟩
  | ⟨a, b+1, c, d, e, f+1⟩ => some ⟨a, b, c+2, d, e+1, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d, e, f+1⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c+1, d, e, f⟩
  | _ => none

/-- R4 drain: with `b = c = 0`, drain `e` into `f`. -/
theorem R4DRAIN : ∀ e a d f, (⟨a, 0, 0, d, e, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0, e+f⟩ := by
  intro e; induction e with
  | zero => intro a d f; rw [Nat.zero_add]; finish
  | succ k ih =>
    intro a d f
    step fm
    apply stepStar_trans (ih a d (f+1))
    rw [show k+(f+1) = (k+1)+f from by ring]
    finish

/-- The interleaved `R1/R2/R3` grind. Output registers `af, df, ef` are supplied with
equations so the strong-induction recursion target is syntactically fixed. The measure
`2b + 4c + d + 7f` strictly decreases; the invariants keep the grind off dead states. -/
theorem MASTERDRAIN : ∀ N a b c d E f af df ef,
    2*b + 4*c + d + 7*f ≤ N →
    (b + c ≥ 1 ∨ f = 0) → b + 2*d ≥ f + 1 →
    af = a + b + 2*c + 3*f → df = b + c + d + f → ef = E + c + 3*f →
    (⟨a, b, c, d, E, f⟩ : Q) [fm]⊢* ⟨af, 0, 0, df, ef, 0⟩ := by
  intro N
  induction N with
  | zero =>
    intro a b c d E f af df ef hN hINV hJ1 haf hdf hef
    exfalso; omega
  | succ N ih =>
    intro a b c d E f af df ef hN hINV hJ1 haf hdf hef
    rcases c with _ | c' <;> rcases d with _ | d'
    · -- c = 0, d = 0
      rcases b with _ | b'
      · exfalso; omega
      · rcases f with _ | f'
        · step fm
          exact ih (a+1) b' 0 1 E 0 af df ef (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
        · step fm
          exact ih a b' 2 0 (E+1) f' af df ef (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
    · -- c = 0, d = d'+1
      rcases b with _ | b'
      · rcases hINV with h | h
        · exfalso; omega
        · subst h
          rw [show af = a from by omega, show df = d'+1 from by omega, show ef = E from by omega]
          finish
      · rcases f with _ | f'
        · step fm
          exact ih (a+1) b' 0 (d'+2) E 0 af df ef (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
        · step fm
          exact ih a b' 2 (d'+1) (E+1) f' af df ef (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
    · -- c = c'+1, d = 0
      rcases b with _ | b'
      · exfalso; omega
      · rcases f with _ | f'
        · step fm
          exact ih (a+1) b' (c'+1) 1 E 0 af df ef (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
        · step fm
          exact ih a b' (c'+1+2) 0 (E+1) f' af df ef (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
    · -- c = c'+1, d = d'+1 : R1 fires
      step fm
      exact ih a (b+2) c' d' (E+1) f af df ef (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)

/-- One canonical macro-step: `(a, d, e) ↦ (a + 3e + 2, d + e + 2, 3e + 1)`. -/
theorem macroStep : ∀ a d e, 1 ≤ a → e ≤ 2*d →
    (⟨a, 0, 0, d, e, 0⟩ : Q) [fm]⊢⁺ ⟨a + 3*e + 2, 0, 0, d + e + 2, 3*e + 1, 0⟩ := by
  intro a d e ha hde
  obtain ⟨a', rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
  refine stepStar_stepPlus_stepPlus (R4DRAIN e (a'+1) d 0) ?_
  step fm
  exact MASTERDRAIN (2*1 + 4*1 + d + 7*e) a' 1 1 d 0 e
    (a'+1 + 3*e + 2) (d + e + 2) (3*e + 1)
    (le_refl _) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)

/-- Canonical invariant family. -/
def P (q : Q) : Prop := ∃ a d e, q = (⟨a, 0, 0, d, e, 0⟩ : Q) ∧ 1 ≤ a ∧ e ≤ 2*d

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨a, d, e, rfl, ha, hde⟩ := hq
  refine ⟨(⟨a + 3*e + 2, 0, 0, d + e + 2, 3*e + 1, 0⟩ : Q),
    ⟨a + 3*e + 2, d + e + 2, 3*e + 1, rfl, by omega, by omega⟩, ?_⟩
  exact macroStep a d e ha hde

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨3, 0, 0, 2, 1, 0⟩ : Q)) (by execute fm 5)
  exact progress_nonhalt P progress ⟨3, 2, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_687
