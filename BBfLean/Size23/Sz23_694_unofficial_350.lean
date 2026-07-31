import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #350: [4/45, 25/14, 297/2, 7/11, 5/3]

Vector representation:
```
 2 -2 -1  0  0
-1  0  2 -1  0
-1  3  0  0  1
 0  0  0  1 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family of states `(0, b, 0, 0, e)`.
Writing `b = 4k+3` and `e = 4j+1` with `j ≤ k ≤ 4j+1`, one macro-step maps the pair
`(k, j) ↦ (k + 5j + 2, 3j + 1)`, i.e. `b ↦ b + 5e + 3` and `e ↦ 3e + 2`; both
registers grow without bound, so the machine never halts.  Each macro decomposes
into four phases: an `R4` chain draining `e` into `d`; an `R5,R1` cap seeding `c`;
an `R2,R1,R1` super-round (`(a,b,d) ↦ (a+3, b-4, d-1)`) draining `b` while `d`
supplies units, followed by a pure-`R2` drain of the remaining `d` into `c`; and a
final `R3/R1` phase draining `c` (with `R3` refilling `b`) that lands on the next
canonical state `(0, 3a+b+4c, 0, 0, a+2c+e)`.  The interleaving keeps the residues
`b ≡ 3 (mod 4)` and `e ≡ 1 (mod 4)`, and the two inequalities `j ≤ k ≤ 4j+1` are
preserved, so the family is closed.  The bootstrap `(1,0,0,0,0) ⊢* (0,11,0,0,5)`
enters the family at `(k, j) = (2, 1)`.

Author: Claude
Tokens used: 177192
-/

namespace Sz23_694_unofficial_350

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Transport a `⊢*` fact along componentwise equalities of the endpoints. -/
theorem starCongr {a b c d e a' b' c' d' e' A B C D E A' B' C' D' E' : ℕ}
    (h : (a, b, c, d, e) [fm]⊢* (a', b', c', d', e'))
    (h1 : A = a) (h2 : B = b) (h3 : C = c) (h4 : D = d) (h5 : E = e)
    (h6 : A' = a') (h7 : B' = b') (h8 : C' = c') (h9 : D' = d') (h10 : E' = e') :
    (A, B, C, D, E) [fm]⊢* (A', B', C', D', E') := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact h

/-- Convenience: all ten endpoint equalities discharged by `omega`. -/
macro "star " h:term : tactic =>
  `(tactic| exact starCongr $h (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega))

/-! ## Single-step lemmas (one per relevant match arm). -/

theorem stepR1 (a b c d e : ℕ) : (a, b+2, c+1, d, e) [fm]⊢ (a+2, b, c, d, e) := rfl

/-- `R2` when `c = 0` (arm 1 fails on the zero `c`). -/
theorem stepR2c0 (a b d e : ℕ) : (a+1, b, 0, d+1, e) [fm]⊢ (a, b, 2, d, e) := by
  rcases b with _ | _ | b <;> rfl

/-- `R2` when `b = 0` (arm 1 fails on the zero `b`). -/
theorem stepR2b0 (a c d e : ℕ) : (a+1, 0, c, d+1, e) [fm]⊢ (a, 0, c+2, d, e) := rfl

/-- `R3` when `c = d = 0`. -/
theorem stepR3 (a b e : ℕ) : (a+1, b, 0, 0, e) [fm]⊢ (a, b+3, 0, 0, e+1) := by
  rcases b with _ | _ | b <;> rfl

/-- `R3` when `b = 0`, `d = 0` (any `c`). -/
theorem stepR3b0 (a c e : ℕ) : (a+1, 0, c, 0, e) [fm]⊢ (a, 3, c, 0, e+1) := rfl

/-- `R3` when `b = 1`, `d = 0` (any `c`). -/
theorem stepR3b1 (a c e : ℕ) : (a+1, 1, c, 0, e) [fm]⊢ (a, 4, c, 0, e+1) := rfl

theorem stepR4 (b d e : ℕ) : (0, b, 0, d, e+1) [fm]⊢ (0, b, 0, d+1, e) := by
  rcases d with _ | d <;> rcases b with _ | _ | b <;> rfl

theorem stepR5 (b d : ℕ) : (0, b+1, 0, d, 0) [fm]⊢ (0, b, 1, d, 0) := by
  rcases d with _ | d <;> rcases b with _ | _ | b <;> rfl

/-! ## Phase lemmas. -/

/-- Phase A: `R4` chain draining `e` into `d`. -/
theorem phaseA : ∀ (e b d : ℕ), (0, b, 0, d, e) [fm]⊢* (0, b, 0, d+e, 0) := by
  intro e
  induction' e with e ih <;> intro b d
  · finish
  · refine stepStar_trans (step_stepStar (stepR4 b d e)) ?_
    star (ih b (d+1))

/-- Pure `R3` drain (`a` into `b` and `e`). -/
theorem pureR3 : ∀ (a b e : ℕ), (a, b, 0, 0, e) [fm]⊢* (0, 3*a+b, 0, 0, e+a) := by
  intro a
  induction' a with a ih <;> intro b e
  · star (show (0, b, 0, 0, e) [fm]⊢* (0, b, 0, 0, e) from ⟨0, rfl⟩)
  · refine stepStar_trans (step_stepStar (stepR3 a b e)) ?_
    star (ih (b+3) (e+1))

/-- Pure `R2` drain of `d` into `c` (with `b = 0`). -/
theorem pureR2 : ∀ (d a c : ℕ), (a+d, 0, c, d, 0) [fm]⊢* (a, 0, c+2*d, 0, 0) := by
  intro d
  induction' d with d ih <;> intro a c
  · finish
  · refine stepStar_trans (step_stepStar (stepR2b0 (a+d) c d 0)) ?_
    star (ih a (c+2))

/-- Super-round: `k` iterations of `(R2, R1, R1)` map `(a+2, b+4k, 0, d+k) ↦
`(a+3k+2, b, 0, d)`. -/
theorem roundBC : ∀ (k a b d : ℕ),
    (a+2, b+4*k, 0, d+k, 0) [fm]⊢* (a+3*k+2, b, 0, d, 0) := by
  intro k
  induction' k with k ih <;> intro a b d
  · finish
  · have h1 : (a+2, b+4*(k+1), 0, d+(k+1), 0) [fm]⊢* (a+1, b+4*(k+1), 2, d+k, 0) := by
      star (step_stepStar (stepR2c0 (a+1) (b+4*(k+1)) (d+k) 0))
    have h2 : (a+1, b+4*(k+1), 2, d+k, 0) [fm]⊢* (a+3, b+4*k+2, 1, d+k, 0) := by
      star (step_stepStar (stepR1 (a+1) (b+4*k+2) 1 (d+k) 0))
    have h3 : (a+3, b+4*k+2, 1, d+k, 0) [fm]⊢* (a+5, b+4*k, 0, d+k, 0) := by
      star (step_stepStar (stepR1 (a+3) (b+4*k) 0 (d+k) 0))
    have h4 : (a+5, b+4*k, 0, d+k, 0) [fm]⊢* (a+3*(k+1)+2, b, 0, d, 0) := by
      star (ih (a+3) b d)
    exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))

/-- Phase C: drain `c` (with `R3` refilling `b`), landing on a canonical state. -/
theorem phaseC : ∀ (c a b e : ℕ), 1 ≤ a →
    (a, b, c, 0, e) [fm]⊢* (0, 3*a+b+4*c, 0, 0, a+2*c+e) := by
  intro c
  induction' c with c ih <;> intro a b e ha
  · star (pureR3 a b e)
  · rcases b with _ | _ | b
    · obtain ⟨a, rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
      refine stepStar_trans (step_stepStar (stepR3b0 a (c+1) e))
        (stepStar_trans (step_stepStar (stepR1 a 1 c 0 (e+1))) ?_)
      star (ih (a+2) 1 (e+1) (by omega))
    · obtain ⟨a, rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
      refine stepStar_trans (step_stepStar (stepR3b1 a (c+1) e))
        (stepStar_trans (step_stepStar (stepR1 a 2 c 0 (e+1))) ?_)
      star (ih (a+2) 2 (e+1) (by omega))
    · refine stepStar_trans (step_stepStar (stepR1 a b c 0 e)) ?_
      star (ih (a+2) b e (by omega))

/-! ## Canonical macro. -/

theorem macroStep (k j : ℕ) (hjk : j ≤ k) (hk4 : k ≤ 4*j+1) :
    (0, 4*k+3, 0, 0, 4*j+1) [fm]⊢⁺ (0, 4*(k+5*j+2)+3, 0, 0, 4*(3*j+1)+1) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = j + t := ⟨k - j, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, m + t = 3*j+1 := ⟨3*j+1 - t, by omega⟩
  have h1 : (0, 4*(j+t)+3, 0, 0, 4*j+1) [fm]⊢* (0, 4*(j+t)+3, 0, m+(j+t), 0) := by
    star (phaseA (4*j+1) (4*(j+t)+3) 0)
  have h2 : (0, 4*(j+t)+3, 0, m+(j+t), 0) [fm]⊢* (0, 4*(j+t)+2, 1, m+(j+t), 0) := by
    star (step_stepStar (stepR5 (4*(j+t)+2) (m+(j+t))))
  have h3 : (0, 4*(j+t)+2, 1, m+(j+t), 0) [fm]⊢* (2, 4*(j+t), 0, m+(j+t), 0) := by
    star (step_stepStar (stepR1 0 (4*(j+t)) 0 (m+(j+t)) 0))
  have h4 : (2, 4*(j+t), 0, m+(j+t), 0) [fm]⊢* (3*(j+t)+2, 0, 0, m, 0) := by
    star (roundBC (j+t) 0 0 m)
  have h5 : (3*(j+t)+2, 0, 0, m, 0) [fm]⊢* (4*t+1, 0, 2*m, 0, 0) := by
    star (pureR2 m (4*t+1) 0)
  have h6 : (4*t+1, 0, 2*m, 0, 0) [fm]⊢*
      (0, 4*((j+t)+5*j+2)+3, 0, 0, 4*(3*j+1)+1) := by
    star (phaseC (2*m) (4*t+1) 0 0 (by omega))
  have chain := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))
  refine stepStar_stepPlus chain (fun h => ?_)
  have h5 : (4*j+1 : ℕ) = 4*(3*j+1)+1 := congrArg (fun q => q.2.2.2.2) h
  omega

theorem nonhalt : ¬halts fm c₀ := by
  have boot : c₀ [fm]⊢* (0, 11, 0, 0, 5) := by unfold c₀; execute fm 12
  apply stepStar_not_halts_not_halts boot
  apply progress_nonhalt
    (fun q => ∃ k j, q = ((0:ℕ), 4*k+3, 0, 0, 4*j+1) ∧ j ≤ k ∧ k ≤ 4*j+1)
  · rintro q ⟨k, j, rfl, hjk, hk4⟩
    exact ⟨(0, 4*(k+5*j+2)+3, 0, 0, 4*(3*j+1)+1),
      ⟨k+5*j+2, 3*j+1, rfl, by omega, by omega⟩, macroStep k j hjk hk4⟩
  · exact ⟨2, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_350
