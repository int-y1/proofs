import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #97: [1/6, 35/2, 4/55, 3/5, 29282/21]

Vector representation:
```
-1 -1  0  0  0
-1  0  1  1  0
 2  0 -1  0 -1
 0  1 -1  0  0
 1 -1  0 -1  4
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `⟨0, 0, 2*m+1, f+m+1, 0⟩`
(all with odd `c` and `a = b = e = 0`). One macro-step maps the parameters
`(m, f)` to `(2*m+2, f+6*m+6)`: register `c` is drained into `b` (rule R4),
`b` is drained into `e` while consuming `d` (rules R5/R1, then R2), and finally
`e` is drained back while regrowing `c` and `d` (rules R3/R2/R2). Since `c`
doubles each macro-step, the machine never halts.

Author: Claude Opus 4.8
Tokens used: 83097
-/

namespace Sz23_694_unofficial_97

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+1, b, c, d, e+4⟩
  | _ => none

/-- Phase A: drain register `c` into `b` using rule R4. -/
theorem phaseA : ∀ c b d, (⟨0, b, c, d, 0⟩ : Q) [fm]⊢* ⟨0, b+c, 0, d, 0⟩ := by
  intro c; induction c with
  | zero => intro b d; exists 0
  | succ c ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b+1) d)
    rw [show b+1+c = b+(c+1) from by ring]; finish

/-- Phase B pairs: each pair R5,R1 moves 2 from `b`, 1 from `d`, and adds 4 to `e`. -/
theorem pairs : ∀ k b D e,
    (⟨0, b+2*k, 0, D+k, e⟩ : Q) [fm]⊢* ⟨0, b, 0, D, e+4*k⟩ := by
  intro k; induction k with
  | zero => intro b D e; exists 0
  | succ k ih =>
    intro b D e
    rw [show b+2*(k+1) = (b+2*k+1)+1 from by ring,
        show D+(k+1) = (D+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih b D (e+4))
    rw [show (e+4)+4*k = e+4*(k+1) from by ring]; finish

/-- Phase C rounds: each round R3,R2,R2 moves 1 from `e`, adds 1 to `c` and 2 to `d`. -/
theorem phaseC : ∀ n C d,
    (⟨0, 0, C+1, d, n⟩ : Q) [fm]⊢* ⟨0, 0, C+1+n, d+2*n, 0⟩ := by
  intro n; induction n with
  | zero => intro C d; exists 0
  | succ n ih =>
    intro C d
    step fm; step fm; step fm
    apply stepStar_trans (ih (C+1) (d+1+1))
    rw [show (C+1)+1+n = C+1+(n+1) from by ring,
        show (d+1+1)+2*n = d+2*(n+1) from by ring]; finish

/-- One macro-step maps the canonical family to itself: `(m, f) → (2*m+2, f+6*m+6)`. -/
theorem main_trans (m f : ℕ) :
    (⟨0, 0, 2*m+1, f+m+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4*m+5, f+8*m+9, 0⟩ := by
  have p1 := phaseA (2*m+1) 0 (f+m+1)
  rw [Nat.zero_add] at p1
  have p2 := pairs m 1 (f+1) 0
  rw [show (1:ℕ)+2*m = 2*m+1 from by ring, show (f+1)+m = f+m+1 from by ring,
      Nat.zero_add] at p2
  have p3 : (⟨0, 1, 0, f+1, 4*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, f+1, 4*m+4⟩ := by
    step fm; step fm; finish
  have p4 := phaseC (4*m+4) 0 (f+1)
  rw [show (0:ℕ)+1 = 1 from rfl, show (1:ℕ)+(4*m+4) = 4*m+5 from by ring,
      show (f+1)+2*(4*m+4) = f+8*m+9 from by ring] at p4
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2)
    (stepPlus_stepStar_stepPlus p3 p4)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 5, 9, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
      (fun p ↦ ⟨0, 0, 2*p.1+1, p.2+p.1+1, 0⟩) (2, 6)
    rintro ⟨m, f⟩
    refine ⟨(2*m+2, f+6*m+6), ?_⟩
    show (⟨0, 0, 2*m+1, f+m+1, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 2*(2*m+2)+1, (f+6*m+6)+(2*m+2)+1, 0⟩
    rw [show 2*(2*m+2)+1 = 4*m+5 from by ring,
        show (f+6*m+6)+(2*m+2)+1 = f+8*m+9 from by ring]
    exact main_trans m f
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 5, 9, 0⟩) (by execute fm 16) key

end Sz23_694_unofficial_97
