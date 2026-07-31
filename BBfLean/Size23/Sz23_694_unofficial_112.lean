import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #112: [1/6, 4/35, 55/2, 3/5, 4802/33]

Vector representation:
```
-1 -1  0  0  0
 2  0 -1 -1  0
-1  0  1  0  1
 0  1 -1  0  0
 1 -1  0  4 -1
```

This Fractran program doesn't halt.

The orbit closes on the canonical family `C(m,e) = (2m+1, 0, 0, 0, e)`, which
`c₀ = (1,0,0,0,0) = C(0,0)` already belongs to. Each cycle runs four phases:
an R3-chain turns register `a` into `c` (raising `e`), an R4-chain moves `c`
into `b`, a b-drain (alternating R5/R1) empties the odd register `b` while
building up `d` and adding `+1` to `a`, and finally a d/e-ramp (alternating
R3/R2) drains `d` back into `a` while growing `e`. The net effect is the clean
affine recurrence `(m,e) ↦ (2m+2, e+5m+4)`, which keeps every canonical state
reachable forever, so the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 100488
-/

namespace Sz23_694_unofficial_112

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c, d+4, e⟩
  | _ => none

/-- Phase 1: R3-chain turns register `a` into `c`, raising `e` in lockstep. -/
theorem phase1 : ∀ a c e, ((a, 0, c, 0, e) : Q) [fm]⊢* ((0, 0, c+a, 0, e+a) : Q) := by
  intro a
  induction' a with a ih <;> intro c e
  · simp only [Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (c+1) (e+1)); ring_nf; finish

/-- Phase 2: R4-chain moves register `c` into `b`. -/
theorem phase2 : ∀ c b e, ((0, b, c, 0, e) : Q) [fm]⊢* ((0, b+c, 0, 0, e) : Q) := by
  intro c
  induction' c with c ih <;> intro b e
  · simp only [Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (b+1) e); ring_nf; finish

/-- One R5/R1 pair of the b-drain: removes 2 from `b`, adds 4 to `d`, drops `e` by 1. -/
theorem pairLemma : ∀ b D e, ((0, b+2, 0, D, e+1) : Q) [fm]⊢* ((0, b, 0, D+4, e) : Q) := by
  intro b D e; step fm; step fm; finish

/-- b-drain: an odd register `b = 2j+1` fully drains, producing `d = D+4(j+1)` and `a = 1`. -/
theorem drain : ∀ j D e, ((0, 2*j+1, 0, D, e+j+1) : Q) [fm]⊢* ((1, 0, 0, D+4*(j+1), e) : Q) := by
  intro j
  induction' j with j ih <;> intro D e
  · step fm; ring_nf; finish
  · rw [show 2*(j+1)+1 = (2*j+1)+2 from by ring, show e+(j+1)+1 = (e+j+1)+1 from by ring]
    apply stepStar_trans (pairLemma (2*j+1) D (e+j+1))
    apply stepStar_trans (ih (D+4) e); ring_nf; finish

/-- Phase 4: d/e-ramp — alternating R3/R2 drains `d` into `a` while growing `e`. -/
theorem phase4 : ∀ d a e, ((a+1, 0, 0, d, e) : Q) [fm]⊢* ((a+1+d, 0, 0, 0, e+d) : Q) := by
  intro d
  induction' d with d ih <;> intro a e
  · simp only [Nat.add_zero]; finish
  · step fm; step fm
    apply stepStar_trans (ih (a+1) (e+1)); ring_nf; finish

/-- The canonical→canonical macro: `C(m,e) ⊢⁺ C(2m+2, e+5m+4)`. -/
theorem macroStep : ∀ m e,
    ((2*m+1, 0, 0, 0, e) : Q) [fm]⊢⁺ ((2*(2*m+2)+1, 0, 0, 0, e+5*m+4) : Q) := by
  intro m e
  have h1 : ((2*m+1, 0, 0, 0, e) : Q) [fm]⊢⁺ ((0, 0, 2*m+1, 0, e+2*m+1) : Q) := by
    step fm
    have h := phase1 (2*m) 1 (e+1)
    rw [show (1:ℕ)+2*m = 2*m+1 from by ring, show e+1+2*m = e+2*m+1 from by ring] at h
    exact h
  have h2 : ((0, 0, 2*m+1, 0, e+2*m+1) : Q) [fm]⊢* ((0, 2*m+1, 0, 0, e+2*m+1) : Q) := by
    have h := phase2 (2*m+1) 0 (e+2*m+1)
    rw [show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at h
    exact h
  have h3 : ((0, 2*m+1, 0, 0, e+2*m+1) : Q) [fm]⊢* ((1, 0, 0, 4*(m+1), e+m) : Q) := by
    have h := drain m 0 (e+m)
    rw [show (e+m)+m+1 = e+2*m+1 from by ring, show (0:ℕ)+4*(m+1) = 4*(m+1) from by ring] at h
    exact h
  have h4 : ((1, 0, 0, 4*(m+1), e+m) : Q) [fm]⊢* ((2*(2*m+2)+1, 0, 0, 0, e+5*m+4) : Q) := by
    have h := phase4 (4*(m+1)) 0 (e+m)
    rw [show (0:ℕ)+1+4*(m+1) = 2*(2*m+2)+1 from by ring,
        show (e+m)+4*(m+1) = e+5*m+4 from by ring,
        show (0:ℕ)+1 = 1 from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus h1 (stepStar_trans h2 (stepStar_trans h3 h4))

theorem nonhalt : ¬halts fm c₀ := by
  unfold c₀
  apply progress_nonhalt_simple (C := fun p : ℕ × ℕ => ((2*p.1+1, 0, 0, 0, p.2) : Q)) (i₀ := (0, 0))
  intro i; obtain ⟨m, e⟩ := i
  exact ⟨(2*m+2, e+5*m+4), macroStep m e⟩

end Sz23_694_unofficial_112
