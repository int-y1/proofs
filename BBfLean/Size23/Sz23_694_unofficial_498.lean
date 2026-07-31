import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #498: [7/15, 4/77, 143/3, 9/2, 5/13, 3/11]

Vector representation:
```
 0 -1 -1  1  0  0
 2  0  0 -1 -1  0
 0 -1  0  0  1  1
-1  2  0  0  0  0
 0  0  1  0  0 -1
 0  1  0  0 -1  0
```

This Fractran program doesn't halt.

Writing states as `(a,b,c,d,e,f)`, the orbit is recurrent on the canonical family
`C(e,f) = (0,0,0,0,e,f)` with `e` even. This machine is the priority-swapped sibling
of #477 (the `d,e→a` diagonal rule now outranks the `b→e,f` transfer rule); the
intermediate step sequences differ in a few phases, but the endpoints and step counts
are identical, so the canonical macro is the same. One macro runs four phases: an `R5`
drain `f → c`, a coupled diagonal that turns `(c,e)` into `a` leaving `c = f-e+1`, a
`c`-drain folding leftover `c` into `d` (with a short odd-`c` twist), then a
`d`-to-`a` conversion and a final `a`-drain that rebuilds `e,f`, giving
`C(e,f) ⊢⁺ C(e+2f, 3f+1)`. Thus `e ↦ e+2f`, `f ↦ 3f+1`; register `e` stays even and
grows (`2,6,20,64,198,…`) while the invariant `e ≤ f ≤ 4e-4` is preserved, so the
coupled drain never runs the size register out and the machine never halts.

Author: Claude
Tokens used: 57102
-/

namespace Sz23_694_unofficial_498

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | ⟨a, b, c, d+1, e+1, f⟩ => some ⟨a+2, b, c, d, e, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a, b, c, d, e+1, f+1⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+2, c, d, e, f⟩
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

/-- `c`-drain round: removes 2 from `c`, adds 2 to `d`, 1 removed from `a`. -/
theorem cround : ∀ a c d, (⟨a + 1, 0, c + 2, d, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d + 2, 0, 0⟩ := by
  intro a c d; step fm; step fm; step fm; finish

/-- Iterated `c`-drain: moves `2k` from `c` into `d`, removing `k` from `a`. -/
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

/-- Odd `c`-tail: consumes the last unit of `c`, adds 1 to `a` and `f`. -/
theorem odd_tail : ∀ a d, (⟨a + 1, 0, 1, d, 0, 0⟩ : Q) [fm]⊢* ⟨a + 2, 0, 0, d, 0, 1⟩ := by
  intro a d; step fm; step fm; step fm; step fm; finish

/-- `d`-to-`a` round: removes 2 from `d`, adds 3 to `a`, 2 to `f`. -/
theorem dround : ∀ a d f, (⟨a + 1, 0, 0, d + 2, 0, f⟩ : Q) [fm]⊢* ⟨a + 4, 0, 0, d, 0, f + 2⟩ := by
  intro a d f; step fm; step fm; step fm; step fm; step fm; finish

/-- Iterated `d`-to-`a`: drains `2j` of `d` into `a` (×3) and `f` (×2). -/
theorem ddrain : ∀ j a d f,
    (⟨a + 1, 0, 0, d + 2 * j, 0, f⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * j, 0, 0, d, 0, f + 2 * j⟩ := by
  intro j
  induction j with
  | zero =>
    intro a d f
    rw [show d + 2 * 0 = d from by ring, show a + 1 + 3 * 0 = a + 1 from by ring,
        show f + 2 * 0 = f from by ring]
    exists 0
  | succ j ih =>
    intro a d f
    have r := dround a (d + 2 * j) f
    rw [show (d + 2 * j) + 2 = d + 2 * (j + 1) from by ring] at r
    apply stepStar_trans r
    have := ih (a + 3) d (f + 2)
    rw [show (a + 3) + 1 = a + 4 from by ring,
        show (a + 3) + 1 + 3 * j = a + 1 + 3 * (j + 1) from by ring,
        show (f + 2) + 2 * j = f + 2 * (j + 1) from by ring] at this
    exact this

/-- `a`-drain round: moves one unit of `a` into `e` and `f` (×2). -/
theorem around : ∀ a e f, (⟨a + 1, 0, 0, 0, e, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e + 2, f + 2⟩ := by
  intro a e f; step fm; step fm; step fm; finish

/-- Iterated `a`-drain: `(a,0,0,0,e,f) ⊢* (0,0,0,0,e+2a,f+2a)`. -/
theorem adrain : ∀ a e f, (⟨a, 0, 0, 0, e, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e + 2 * a, f + 2 * a⟩ := by
  intro a
  induction a with
  | zero => intro e f; rw [show e + 2 * 0 = e from by ring, show f + 2 * 0 = f from by ring]; exists 0
  | succ a ih =>
    intro e f
    have r := around a e f
    apply stepStar_trans r
    have := ih (e + 2) (f + 2)
    rw [show (e + 2) + 2 * a = e + 2 * (a + 1) from by ring,
        show (f + 2) + 2 * a = f + 2 * (a + 1) from by ring] at this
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
    have d1 := ddrain k a 0 0
    have a1 := adrain (a + 1 + 3 * k) 0 (0 + 2 * k)
    have hall := stepStar_trans c1 (stepStar_trans d1 a1)
    rw [show (a + 1) + k = a + 1 + k from by ring] at hall
    rw [show (0 : ℕ) + 2 * k = 2 * k from by ring] at hall
    rw [show (0 : ℕ) + 2 * (a + 1 + 3 * k) = 2 * (a + 1 + k) + 2 * (2 * k) from by ring] at hall
    rw [show 2 * k + 2 * (a + 1 + 3 * k) = 2 * (a + 1 + k) + 3 * (2 * k) from by ring] at hall
    exact hall
  · subst hk
    obtain ⟨a, ha⟩ : ∃ a, A = a + 1 + k := ⟨A - 1 - k, by omega⟩
    subst ha
    have c1 := cdrain k (a + 1) 1 0
    have ot := odd_tail a (0 + 2 * k)
    have d1 := ddrain k (a + 1) 0 1
    have a1 := adrain ((a + 1) + 1 + 3 * k) 0 (1 + 2 * k)
    have hall := stepStar_trans c1 (stepStar_trans ot (stepStar_trans d1 a1))
    rw [show (a + 1) + k = a + 1 + k from by ring] at hall
    rw [show 1 + 2 * k = 2 * k + 1 from by ring] at hall
    rw [show (0 : ℕ) + 2 * ((a + 1) + 1 + 3 * k) = 2 * (a + 1 + k) + 2 * (2 * k + 1) from by ring] at hall
    rw [show (2 * k + 1) + 2 * ((a + 1) + 1 + 3 * k) = 2 * (a + 1 + k) + 3 * (2 * k + 1) from by ring] at hall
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

end Sz23_694_unofficial_498
