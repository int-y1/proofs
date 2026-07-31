import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #454: [63/10, 77/2, 28/33, 5/49, 3/7]

Vector representation:
```
-1  2 -1  1  0
-1  0  0  1  1
 2 -1  0  1 -1
 0  0  1 -2  0
 0  1  0 -1  0
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states `(0, 0, 0, 2k+1, e)` whose `d`-register
`2k+1` is a power of `3`, and the counter `e` grows so that `2e ≥ k+2` stays invariant.
Each macro round runs four phases: an `R4` chain draining `d` into `c` (ending with one
`R5`), an interleaved `R3,R1,R1` super-loop draining `c` by `2` per round (with a short
`R3,R1,R2` tail when `k` is odd, i.e. `c` is odd), and an `R3,R2,R2` super-loop draining
`b` into `d` and `e`. Together they carry `(0,0,0,2k+1,e) ⊢⁺ (0,0,0,2(3k+1)+1, e+k+1)`,
so `k ↦ 3k+1` and `e ↦ e+k+1`. Since `2e ≥ k+2` is preserved and suffices for every
phase, this macro is total over the reachable family and the machine never halts,
bootstrapping from `c₀` (1 step) to `(0,0,0,1,1)`.

Author: Claude (Opus 4.8)
Tokens used: 132649
-/

namespace Sz23_694_unofficial_454

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase 1a: the `R4` chain, draining `d` into `c` while `d` stays odd. -/
theorem r4chain : ∀ j c e, (⟨0,0,c,2*j+1,e⟩:Q) [fm]⊢* ⟨0,0,c+j,1,e⟩ := by
  intro j; induction' j with j ih <;> intro c e
  · exists 0
  · rw [show 2*(j+1)+1 = (2*j+1)+2 from by ring]
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show c+1+j = c+(j+1) from by ring]; finish

/-- Phase 1: `R4` chain then one `R5`, turning `(0,0,0,2j+1,e)` into `(0,1,j,0,e)`. -/
theorem phase1 : ∀ j e, (⟨0,0,0,2*j+1,e⟩:Q) [fm]⊢⁺ ⟨0,1,j,0,e⟩ := by
  intro j e
  have h := r4chain j 0 e
  rw [Nat.zero_add] at h
  exact stepStar_step_stepPlus h rfl

/-- Phase 2: the `R3,R1,R1` super-loop draining `c` by `2` per round. -/
theorem phase2loop : ∀ t b c d e, (⟨0,b+1,c+2*t,d,e+t⟩:Q) [fm]⊢* ⟨0,b+1+3*t,c,d+3*t,e⟩ := by
  intro t; induction' t with t ih <;> intro b c d e
  · exists 0
  · rw [show c+2*(t+1) = (c+2*t+1)+1 from by ring, show e+(t+1) = (e+t)+1 from by ring,
      show b+1+3*(t+1) = b+3+1+3*t from by ring, show d+3*(t+1) = d+3+3*t from by ring]
    step fm; step fm; step fm
    apply stepStar_trans _ (ih (b+3) c (d+3) e)
    rw [show b+2+2 = b+3+1 from by ring, show d+1+1+1 = d+3 from by ring]; finish

/-- Odd tail: when `c` drains to `1`, an `R3,R1,R2` triple clears it. -/
theorem tail : ∀ B d e, (⟨0,B+1,1,d,e+1⟩:Q) [fm]⊢* ⟨0,B+2,0,d+3,e+1⟩ := by
  intro B d e
  step fm; step fm; step fm; finish

/-- Phase 3: the `R3,R2,R2` super-loop draining `b` into `d` and `e`. -/
theorem phase3loop : ∀ B d e, (⟨0,B,0,d,e+1⟩:Q) [fm]⊢* ⟨0,0,0,d+3*B,e+1+B⟩ := by
  intro B; induction' B with B ih <;> intro d e
  · exists 0
  · rw [show d+3*(B+1) = d+3+3*B from by ring, show e+1+(B+1) = e+1+1+B from by ring]
    step fm; step fm; step fm
    apply stepStar_trans _ (ih (d+3) (e+1))
    rw [show d+1+1+1 = d+3 from by ring]; finish

/-- The macro round `(0,0,0,2k+1,e) ⊢⁺ (0,0,0,2(3k+1)+1, e+k+1)`, valid when `2e ≥ k+2`. -/
theorem macroStep : ∀ k e, 2*e ≥ k+2 →
    (⟨0,0,0,2*k+1,e⟩:Q) [fm]⊢⁺ ⟨0,0,0,2*(3*k+1)+1, e+k+1⟩ := by
  intro k e hinv
  rcases Nat.even_or_odd' k with ⟨m, hk | hk⟩
  · subst hk
    have hem : e ≥ m+1 := by omega
    have h1 := phase1 (2*m) e
    have h2 := phase2loop m 0 0 0 (e-m)
    rw [show (0:ℕ)+2*m = 2*m from by ring, show (e-m)+m = e from by omega,
        show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+3*m = 3*m from by ring] at h2
    have h3 := phase3loop (1+3*m) (3*m) (e-m-1)
    rw [show (e-m-1)+1 = e-m from by omega,
        show 3*m+3*(1+3*m) = 2*(3*(2*m)+1)+1 from by ring,
        show (e-m)+(1+3*m) = e+(2*m)+1 from by omega] at h3
    exact stepPlus_stepStar_stepPlus h1 (stepStar_trans h2 h3)
  · subst hk
    have hem : e ≥ m+1 := by omega
    have h1 := phase1 (2*m+1) e
    have h2 := phase2loop m 0 1 0 (e-m)
    rw [show (1:ℕ)+2*m = 2*m+1 from by ring, show (e-m)+m = e from by omega,
        show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+3*m = 3*m from by ring] at h2
    have htail := tail (3*m) (3*m) (e-m-1)
    rw [show (3:ℕ)*m+1 = 1+3*m from by ring, show (e-m-1)+1 = e-m from by omega] at htail
    have h3 := phase3loop (3*m+2) (3*m+3) (e-m-1)
    rw [show (e-m-1)+1 = e-m from by omega,
        show (3*m+3)+3*(3*m+2) = 2*(3*(2*m+1)+1)+1 from by ring,
        show (e-m)+(3*m+2) = e+(2*m+1)+1 from by omega] at h3
    exact stepPlus_stepStar_stepPlus h1 (stepStar_trans h2 (stepStar_trans htail h3))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,0,0,1,1⟩) (by execute fm 1)
  apply progress_nonhalt (P := fun q ↦ ∃ k e, q = (⟨0,0,0,2*k+1,e⟩:Q) ∧ 2*e ≥ k+2)
  · rintro c ⟨k, e, rfl, hinv⟩
    exact ⟨⟨0,0,0,2*(3*k+1)+1,e+k+1⟩, ⟨3*k+1, e+k+1, rfl, by omega⟩, macroStep k e hinv⟩
  · exact ⟨0, 1, rfl, by omega⟩

end Sz23_694_unofficial_454
