import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #408: [5/6, 539/2, 22/35, 3/7, 20/33]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  2  1
 1  0 -1 -1  1
 0  1  0 -1  0
 2 -1  1  0 -1
```

This Fractran program doesn't halt. It is matrix-similar to #407: the only change is
that rule R3 (`⟨a,b,c+1,d+1,e⟩ ⊢ ⟨a+1,b,c,d,e+1⟩`) now also increments `e`. The orbit
funnels into a canonical family `⟨0,0,0,D,E⟩` where only `d` and `E` are nonzero. From
such a state the machine drains `d` into `b` (rule R4), runs a `R5,R1,R1` "grind" that
converts `b` into `c` three-at-a-time while consuming `E`, finishes with a short
`R5`-triggered tail, then an `R2,R3` "descent" that rebuilds a larger `⟨0,0,0,D',E'⟩`.
Because `D` is always `≡ 1` or `2 (mod 3)` (never `0`), the grind never lands on the
halting residue, and the two forms alternate: writing `D = 3m+2` (form X) or `D = 3m+1`
(form Y) with `E = m+1+g`, the extra R3 increment makes `E` grow faster than in #407 —
each macro maps `X(m,g) ⊢⁺ Y(m+1, g+5m+3)` and `Y(m,g) ⊢⁺ X(m+1, g+5m+2)`, an odometer
whose carry `g` grows without bound. So the machine loops forever through ever-larger
canonical states.

Author: Claude
Tokens used: 56946
-/

namespace Sz23_694_unofficial_408

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c+1, d, e⟩
  | _ => none

/-- One R5 step from a drained state (`c` symbolic, so split it to reduce the match). -/
theorem r5 (b c e : ℕ) : (⟨0, b+1, c, 0, e+1⟩ : Q) [fm]⊢ ⟨2, b, c+1, 0, e⟩ := by
  rcases c with _ | c <;> rfl

/-- One R4 step (draining `d` into `b`; `b` and `E` symbolic, so split them). -/
theorem r4 (b d E : ℕ) : (⟨0, b, 0, d+1, E⟩ : Q) [fm]⊢ ⟨0, b+1, 0, d, E⟩ := by
  rcases b with _ | b <;> rcases E with _ | E <;> rfl

/-- Drain phase: repeatedly apply R4 to move `d` into `b`. -/
theorem drain : ∀ D b E, (⟨0, b, 0, D, E⟩ : Q) [fm]⊢* ⟨0, b+D, 0, 0, E⟩ := by
  intro D
  induction' D with D ih <;> intro b E
  · exact ⟨0, rfl⟩
  · refine stepStar_trans (step_stepStar (r4 b D E)) ?_
    rw [show b+(D+1) = (b+1)+D from by ring]
    exact ih (b+1) E

theorem drain0 (D E : ℕ) : (⟨0, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, D, 0, 0, E⟩ := by
  have h := drain D 0 E
  rwa [Nat.zero_add] at h

/-- One grind unit `R5,R1,R1`: `⟨0,b+3,c,0,e+1⟩ ⊢* ⟨0,b,c+3,0,e⟩`. -/
theorem unit (b c e : ℕ) : (⟨0, b+3, c, 0, e+1⟩ : Q) [fm]⊢* ⟨0, b, c+3, 0, e⟩ := by
  refine stepStar_trans (step_stepStar (r5 (b+2) c e)) ?_
  step fm
  step fm
  finish

/-- Grind phase: `u` units of `R5,R1,R1`. -/
theorem grind : ∀ u b c e, (⟨0, b+3*u, c, 0, e+u⟩ : Q) [fm]⊢* ⟨0, b, c+3*u, 0, e⟩ := by
  intro u
  induction' u with u ih <;> intro b c e
  · exact ⟨0, rfl⟩
  · rw [show b+3*(u+1) = (b+3*u)+3 from by ring,
        show e+(u+1) = (e+u)+1 from by ring,
        show c+3*(u+1) = (c+3)+3*u from by ring]
    exact stepStar_trans (unit (b+3*u) c (e+u)) (ih b (c+3) e)

/-- Tail for form X (`b` grinds down to 2): `R5,R1,R2,R3` (R3 adds `e`). -/
theorem tailX (C e : ℕ) : (⟨0, 2, C, 0, e+1⟩ : Q) [fm]⊢* ⟨1, 0, C+1, 1, e+2⟩ := by
  refine stepStar_trans (step_stepStar (r5 1 C e)) ?_
  step fm
  step fm
  step fm
  finish

/-- Tail for form Y (`b` grinds down to 1): `R5,R2,R2,R3` (R3 adds `e`). -/
theorem tailY (C e : ℕ) : (⟨0, 1, C, 0, e+1⟩ : Q) [fm]⊢* ⟨1, 0, C, 3, e+3⟩ := by
  refine stepStar_trans (step_stepStar (r5 0 C e)) ?_
  step fm
  step fm
  step fm
  finish

/-- Descent phase: `R2,R3` alternation draining `c` into `d`,`e`, ending canonical.
Each round adds `2` to `e` (R2 once, R3 once). -/
theorem descent : ∀ c d e, (⟨1, 0, c, d, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+c+2, e+2*c+1⟩ := by
  intro c
  induction' c with c ih <;> intro d e
  · step fm; finish
  · step fm; step fm
    rw [show d+(c+1)+2 = (d+1)+c+2 from by ring,
        show e+2*(c+1)+1 = (e+2)+2*c+1 from by ring]
    exact stepPlus_stepStar (ih (d+1) (e+2))

/-- Macro from form X to form Y. -/
theorem macroX (m g : ℕ) :
    (⟨0, 0, 0, 3*m+2, m+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*(m+1)+1, (m+1)+1+(g+5*m+3)⟩ := by
  rw [show 3*(m+1)+1 = 1+(3*m+1)+2 from by ring,
      show (m+1)+1+(g+5*m+3) = (g+2)+2*(3*m+1)+1 from by ring]
  refine stepStar_stepPlus_stepPlus (drain0 (3*m+2) (m+1+g)) ?_
  refine stepStar_stepPlus_stepPlus (c₂ := ⟨0, 2, 3*m, 0, g+1⟩) ?_ ?_
  · have h := grind m 2 0 (g+1)
    rw [show 2+3*m = 3*m+2 from by ring, show (g+1)+m = m+1+g from by ring,
        show (0:ℕ)+3*m = 3*m from by ring] at h
    exact h
  · refine stepStar_stepPlus_stepPlus (tailX (3*m) g) ?_
    exact descent (3*m+1) 1 (g+2)

/-- Macro from form Y to form X. -/
theorem macroY (m g : ℕ) :
    (⟨0, 0, 0, 3*m+1, m+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*(m+1)+2, (m+1)+1+(g+5*m+2)⟩ := by
  rw [show 3*(m+1)+2 = 3+(3*m)+2 from by ring,
      show (m+1)+1+(g+5*m+2) = (g+3)+2*(3*m)+1 from by ring]
  refine stepStar_stepPlus_stepPlus (drain0 (3*m+1) (m+1+g)) ?_
  refine stepStar_stepPlus_stepPlus (c₂ := ⟨0, 1, 3*m, 0, g+1⟩) ?_ ?_
  · have h := grind m 1 0 (g+1)
    rw [show 1+3*m = 3*m+1 from by ring, show (g+1)+m = m+1+g from by ring,
        show (0:ℕ)+3*m = 3*m from by ring] at h
    exact h
  · refine stepStar_stepPlus_stepPlus (tailY (3*m) g) ?_
    exact descent (3*m) 3 (g+3)

/-- The alternating canonical family (form X for `false`, form Y for `true`). -/
def Cf : Bool × ℕ × ℕ → Q
  | (false, m, g) => ⟨0, 0, 0, 3*m+2, m+1+g⟩
  | (true, m, g) => ⟨0, 0, 0, 3*m+1, m+1+g⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 2, 1⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) Cf (false, 0, 0)
  intro i
  obtain ⟨p, m, g⟩ := i
  cases p
  · exact ⟨(true, m+1, g+5*m+3), macroX m g⟩
  · exact ⟨(false, m+1, g+5*m+2), macroY m g⟩

end Sz23_694_unofficial_408
