import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #499: [7/15, 4/77, 9/2, 143/3, 5/13, 3/11]

Vector representation:
```
 0 -1 -1  1  0  0
 2  0  0 -1 -1  0
-1  2  0  0  0  0
 0 -1  0  0  1  1
 0  0  1  0  0 -1
 0  1  0  0 -1  0
```

This Fractran program doesn't halt.

Writing states as `(a,b,c,d,e,f)`, the orbit is recurrent on the canonical family
`C(e,f) = (0,0,0,0,e,f)` with `e` even. This machine is the priority-swapped sibling
of #498: the `a → 2b` rule now outranks the `b → e,f` transfer rule, so the tail
drain interleaves differently, but the endpoints and step counts are identical, so the
canonical macro is the same. One macro runs four phases: an `R5` drain `f → c`, a
coupled diagonal that turns `(c,e)` into `a` leaving `c = f-e+1`, a `c`-fold that pours
leftover `c` into `d` (with a short odd-`c` twist), then an interleaved `d`-drain that
converts `d` into `f` while pumping `b`, and a final `b`-drain that rebuilds `e,f`,
giving `C(e,f) ⊢⁺ C(e+2f, 3f+1)`. Thus `e ↦ e+2f`, `f ↦ 3f+1`; register `e` stays even
and grows (`2,6,20,64,198,…`) while the invariant `e ≤ f ≤ 4e-4` is preserved, so the
coupled drain never runs the size register out and the machine never halts.

Author: Claude
Tokens used: 99498
-/

namespace Sz23_694_unofficial_499

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | ⟨a, b, c, d+1, e+1, f⟩ => some ⟨a+2, b, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a, b, c, d, e+1, f+1⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-- `R5` drain: move all of `f` into `c`. -/
theorem fdrain : ∀ f c e, (⟨0, 0, c, 0, e, f⟩ : Q) [fm]⊢* ⟨0, 0, c + f, 0, e, 0⟩ := by
  intro f
  induction f with
  | zero => intro c e; rw [show c + 0 = c from by ring]; exists 0
  | succ f ih =>
    intro c e
    step fm
    have := ih (c + 1) e
    rw [show (c + 1) + f = c + (f + 1) from by ring] at this
    exact this

/-- Diagonal opening round. -/
theorem dgopen : ∀ c e, (⟨0, 0, c + 1, 0, e + 2, 0⟩ : Q) [fm]⊢* ⟨2, 0, c, 0, e, 0⟩ := by
  intro c e; step fm; step fm; step fm; finish

/-- Diagonal steady round: removes 2 from `c`, 2 from `e`, adds 3 to `a`. -/
theorem dground : ∀ a c e, (⟨a + 1, 0, c + 2, 0, e + 2, 0⟩ : Q) [fm]⊢* ⟨a + 4, 0, c, 0, e, 0⟩ := by
  intro a c e; step fm; step fm; step fm; step fm; step fm; finish

/-- Iterated steady rounds draining `c` and `e` by `2j` each. -/
theorem dgchain : ∀ j a c e,
    (⟨a + 1, 0, c + 2 * j, 0, e + 2 * j, 0⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * j, 0, c, 0, e, 0⟩ := by
  intro j
  induction j with
  | zero =>
    intro a c e
    rw [show c + 2 * 0 = c from by ring, show e + 2 * 0 = e from by ring,
        show a + 1 + 3 * 0 = a + 1 from by ring]
    exists 0
  | succ j ih =>
    intro a c e
    have r := dground a (c + 2 * j) (e + 2 * j)
    rw [show (c + 2 * j) + 2 = c + 2 * (j + 1) from by ring,
        show (e + 2 * j) + 2 = e + 2 * (j + 1) from by ring] at r
    apply stepStar_trans r
    have := ih (a + 3) c e
    rw [show (a + 3) + 1 = a + 4 from by ring,
        show (a + 3) + 1 + 3 * j = a + 1 + 3 * (j + 1) from by ring] at this
    exact this

/-- Full diagonal: turns `(c,e)` into `a`, leaving `c = L`. -/
theorem diagonal : ∀ M L,
    (⟨0, 0, 2 * M + 1 + L, 0, 2 * M + 2, 0⟩ : Q) [fm]⊢* ⟨3 * M + 2, 0, L, 0, 0, 0⟩ := by
  intro M L
  have o := dgopen (2 * M + L) (2 * M)
  rw [show (2 * M + L) + 1 = 2 * M + 1 + L from by ring] at o
  have ch := dgchain M 1 L 0
  rw [show (1 : ℕ) + 1 = 2 from by ring, show L + 2 * M = 2 * M + L from by ring,
      show (0 : ℕ) + 2 * M = 2 * M from by ring, show (1 : ℕ) + 1 + 3 * M = 3 * M + 2 from by ring] at ch
  exact stepStar_trans o ch

/-- `c`-fold round: removes 2 from `c`, adds 2 to `d`, 1 removed from `a` (via `R3,R1,R1`). -/
theorem cround : ∀ a c d, (⟨a + 1, 0, c + 2, d, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d + 2, 0, 0⟩ := by
  intro a c d; step fm; step fm; step fm; finish

/-- Iterated `c`-fold: moves `2k` from `c` into `d`, removing `k` from `a`. -/
theorem cdrain : ∀ k a c d,
    (⟨a + k, 0, c + 2 * k, d, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d + 2 * k, 0, 0⟩ := by
  intro k
  induction k with
  | zero =>
    intro a c d
    rw [show a + 0 = a from by ring, show c + 2 * 0 = c from by ring, show d + 2 * 0 = d from by ring]
    exists 0
  | succ k ih =>
    intro a c d
    have r := cround (a + k) (c + 2 * k) d
    rw [show (a + k) + 1 = a + (k + 1) from by ring,
        show (c + 2 * k) + 2 = c + 2 * (k + 1) from by ring] at r
    apply stepStar_trans r
    have := ih a c (d + 2)
    rw [show (d + 2) + 2 * k = d + 2 * (k + 1) from by ring] at this
    exact this

/-- Odd `c`-tail: consumes the last unit of `c`, folding it into `d` (via `R3,R1`). -/
theorem odd_tail : ∀ a d, (⟨a + 1, 0, 1, d, 0, 0⟩ : Q) [fm]⊢* ⟨a, 1, 0, d + 1, 0, 0⟩ := by
  intro a d; step fm; step fm; finish

/-- `a`-to-`b` drain: `R3` pours all of `a` into `b` (doubling it). Needs `c = 0`. -/
theorem atob : ∀ a b d, (⟨a, b, 0, d, 0, 0⟩ : Q) [fm]⊢* ⟨0, b + 2 * a, 0, d, 0, 0⟩ := by
  intro a
  induction a with
  | zero => intro b d; rw [show b + 2 * 0 = b from by ring]; exists 0
  | succ a ih =>
    intro b d
    step fm
    have := ih (b + 2) d
    rw [show (b + 2) + 2 * a = b + 2 * (a + 1) from by ring] at this
    exact this

/-- Interleaved `d`-round (`R4,R2,R3,R3`): removes 1 from `d`, adds 3 to `b`, 1 to `f`. -/
theorem dround : ∀ b d f, (⟨0, b + 1, 0, d + 1, 0, f⟩ : Q) [fm]⊢* ⟨0, b + 4, 0, d, 0, f + 1⟩ := by
  intro b d f; step fm; step fm; step fm; step fm; finish

/-- Iterated `d`-round: drains all of `d` into `f`, pumping `b` by `3d`. -/
theorem ddrain : ∀ D b f, (⟨0, b + 1, 0, D, 0, f⟩ : Q) [fm]⊢* ⟨0, b + 1 + 3 * D, 0, 0, 0, f + D⟩ := by
  intro D
  induction D with
  | zero =>
    intro b f
    rw [show b + 1 + 3 * 0 = b + 1 from by ring, show f + 0 = f from by ring]
    exists 0
  | succ D ih =>
    intro b f
    have r := dround b D f
    apply stepStar_trans r
    have := ih (b + 3) (f + 1)
    rw [show (b + 3) + 1 = b + 4 from by ring,
        show (b + 3) + 1 + 3 * D = b + 1 + 3 * (D + 1) from by ring,
        show (f + 1) + D = f + (D + 1) from by ring] at this
    exact this

/-- `b`-drain (`R4`): pours all of `b` into `e` and `f`. -/
theorem bdrain : ∀ b e f, (⟨0, b, 0, 0, e, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e + b, f + b⟩ := by
  intro b
  induction b with
  | zero => intro e f; rw [show e + 0 = e from by ring, show f + 0 = f from by ring]; exists 0
  | succ b ih =>
    intro e f
    step fm
    have := ih (e + 1) (f + 1)
    rw [show (e + 1) + b = e + (b + 1) from by ring,
        show (f + 1) + b = f + (b + 1) from by ring] at this
    exact this

/-- Tail phase: `(A,0,C,0,0,0) ⊢* (0,0,0,0,2A+2C,2A+3C)` provided `C+1 ≤ 2A`. -/
theorem phaseC : ∀ A C, C + 1 ≤ 2 * A →
    (⟨A, 0, C, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 2 * A + 2 * C, 2 * A + 3 * C⟩ := by
  intro A C h
  obtain ⟨k, hk | hk⟩ : ∃ k, C = 2 * k ∨ C = 2 * k + 1 := ⟨C / 2, by omega⟩
  · subst hk
    obtain ⟨a, ha⟩ : ∃ a, A = a + 1 + k := ⟨A - 1 - k, by omega⟩
    subst ha
    have c1 := cdrain k (a + 1) 0 0
    have c2 := atob (a + 1) 0 (2 * k)
    have c3 := ddrain (2 * k) (2 * a + 1) 0
    have c4 := bdrain (2 * a + 2 + 6 * k) 0 (2 * k)
    rw [show (0 : ℕ) + 2 * k = 2 * k from by ring] at c1
    rw [show (0 : ℕ) + 2 * (a + 1) = 2 * a + 2 from by ring] at c2
    rw [show (2 * a + 1) + 1 + 3 * (2 * k) = 2 * a + 2 + 6 * k from by ring,
        show (2 * a + 1) + 1 = 2 * a + 2 from by ring,
        show (0 : ℕ) + 2 * k = 2 * k from by ring] at c3
    rw [show (0 : ℕ) + (2 * a + 2 + 6 * k) = 2 * a + 2 + 6 * k from by ring,
        show 2 * k + (2 * a + 2 + 6 * k) = 2 * a + 2 + 8 * k from by ring] at c4
    have hall := stepStar_trans c1 (stepStar_trans c2 (stepStar_trans c3 c4))
    rw [show 2 * (a + 1 + k) + 2 * (2 * k) = 2 * a + 2 + 6 * k from by ring,
        show 2 * (a + 1 + k) + 3 * (2 * k) = 2 * a + 2 + 8 * k from by ring]
    exact hall
  · subst hk
    obtain ⟨a, ha⟩ : ∃ a, A = a + 1 + k := ⟨A - 1 - k, by omega⟩
    subst ha
    have c1 := cdrain k (a + 1) 1 0
    have c2 := odd_tail a (2 * k)
    have c3 := atob a 1 (2 * k + 1)
    have c4 := ddrain (2 * k + 1) (2 * a) 0
    have c5 := bdrain (2 * a + 6 * k + 4) 0 (2 * k + 1)
    rw [show (1 : ℕ) + 2 * k = 2 * k + 1 from by ring,
        show (0 : ℕ) + 2 * k = 2 * k from by ring] at c1
    rw [show 1 + 2 * a = 2 * a + 1 from by ring] at c3
    rw [show 2 * a + 1 + 3 * (2 * k + 1) = 2 * a + 6 * k + 4 from by ring,
        show (0 : ℕ) + (2 * k + 1) = 2 * k + 1 from by ring] at c4
    rw [show (0 : ℕ) + (2 * a + 6 * k + 4) = 2 * a + 6 * k + 4 from by ring,
        show (2 * k + 1) + (2 * a + 6 * k + 4) = 2 * a + 8 * k + 5 from by ring] at c5
    have hall := stepStar_trans c1 (stepStar_trans c2 (stepStar_trans c3 (stepStar_trans c4 c5)))
    rw [show 2 * (a + 1 + k) + 2 * (2 * k + 1) = 2 * a + 6 * k + 4 from by ring,
        show 2 * (a + 1 + k) + 3 * (2 * k + 1) = 2 * a + 8 * k + 5 from by ring]
    exact hall

/-- The canonical macro `C(e,f) ⊢⁺ C(e+2f, 3f+1)` for `e = 2M+2`, `f = 2M+2+t`. -/
theorem macroStep : ∀ M t, t ≤ 6 * M + 2 →
    (⟨0, 0, 0, 0, 2 * M + 2, 2 * M + 2 + t⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 0, 6 * M + 6 + 2 * t, 6 * M + 3 * t + 7⟩ := by
  intro M t ht
  have h1 := fdrain (2 * M + 2 + t) 0 (2 * M + 2)
  rw [show (0 : ℕ) + (2 * M + 2 + t) = 2 * M + 2 + t from by ring] at h1
  have h2 := diagonal M (t + 1)
  rw [show 2 * M + 1 + (t + 1) = 2 * M + 2 + t from by ring] at h2
  have h3 := phaseC (3 * M + 2) (t + 1) (by omega)
  rw [show 2 * (3 * M + 2) + 2 * (t + 1) = 6 * M + 6 + 2 * t from by ring,
      show 2 * (3 * M + 2) + 3 * (t + 1) = 6 * M + 3 * t + 7 from by ring] at h3
  have hall := stepStar_trans h1 (stepStar_trans h2 h3)
  refine stepStar_stepPlus hall (fun h => ?_)
  simp only [Prod.mk.injEq] at h
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 0, 2, 2⟩) (by execute fm 3)
  apply progress_nonhalt (fm := fm)
    (P := fun q => ∃ M t : ℕ, q = ⟨0, 0, 0, 0, 2 * M + 2, 2 * M + 2 + t⟩ ∧ t ≤ 6 * M + 2)
  · rintro c ⟨M, t, rfl, ht⟩
    refine ⟨⟨0, 0, 0, 0, 2 * (3 * M + 2 + t) + 2, 2 * (3 * M + 2 + t) + 2 + (t + 1)⟩,
      ⟨3 * M + 2 + t, t + 1, rfl, by omega⟩, ?_⟩
    have hm := macroStep M t ht
    rw [show 6 * M + 6 + 2 * t = 2 * (3 * M + 2 + t) + 2 from by ring,
        show 6 * M + 3 * t + 7 = 2 * (3 * M + 2 + t) + 2 + (t + 1) from by ring] at hm
    exact hm
  · exact ⟨0, 0, rfl, by omega⟩

end Sz23_694_unofficial_499
