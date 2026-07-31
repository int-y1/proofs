import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #492: [7/15, 4/3, 3/154, 605/2, 63/5]

Vector representation:
```
 0 -1 -1  1  0
 2 -1  0  0  0
-1  1  0 -1 -1
-1  0  1  0  2
 0  2 -1  1  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(a, e) = (a, 0, 0, 0, e)` with
`a ≡ 1` or `5 (mod 6)`. Each sub-cycle runs four phases: an `R4` chain drains `a`
into `c` (adding `2a` to `e`), an `R5,R1,R1`-round `c`-drain pours `c` into `d` with
a short `c mod 3` tail, an `R2` `b`-drain seeds `a`, and an `R3,R2` `d`-drain rebuilds
`a` (using up `d` from `e`). The net effect keeps `a` growing: `a ↦ a+4` when
`a ≡ 1 (mod 6)` and `a ↦ a+2` when `a ≡ 5 (mod 6)`, while `e ↦ e+a` each sub-cycle.
Starting from `a = 1`, the residue oscillates `1,5,1,5,… (mod 6)` forever, so a
two-step macro `C(6k+1, e) ⊢⁺ C(6(k+1)+1, e+12k+6)` keeps the orbit alive and the
machine never halts.

Author: Claude
Tokens used: 94648
-/

namespace Sz23_694_unofficial_492

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+2⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | _ => none

/-- `R4` chain: with `b = d = 0`, each step moves one unit of `a` into `c` and `+2` to `e`. -/
theorem phaseA : ∀ n c e, (⟨n, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + n, 0, e + 2 * n⟩ := by
  intro n; induction n with
  | zero =>
    intro c e
    rw [show c + 0 = c from by ring, show e + 2 * 0 = e from by ring]; exists 0
  | succ n ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) (e + 2))
    rw [show (c + 1) + n = c + (n + 1) from by ring,
        show (e + 2) + 2 * n = e + 2 * (n + 1) from by ring]; finish

/-- `c`-drain rounds (`R5`,`R1`,`R1`): each round removes 3 from `c` and adds 3 to `d`. -/
theorem rounds : ∀ m c d e, (⟨0, 0, c + 3 * m, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 3 * m, e⟩ := by
  intro m; induction m with
  | zero =>
    intro c d e
    rw [show c + 3 * 0 = c from by ring, show d + 3 * 0 = d from by ring]; exists 0
  | succ m ih =>
    intro c d e
    rw [show c + 3 * (m + 1) = (c + 3 * m) + 3 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih c (d + 3) e)
    rw [show (d + 3) + 3 * m = d + 3 * (m + 1) from by ring]; finish

/-- `c ≡ 1 (mod 3)` tail then `b`-drain: `(0,0,1,d,e) ⊢⁺ (4,0,0,d+1,e)` (`R5`,`R2`,`R2`). -/
theorem midA : ∀ d e, (⟨0, 0, 1, d, e⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, d + 1, e⟩ := by
  intro d e
  step fm
  step fm
  step fm
  finish

/-- `c ≡ 2 (mod 3)` tail then `b`-drain: `(0,0,2,d,e) ⊢⁺ (2,0,0,d+2,e)` (`R5`,`R1`,`R2`). -/
theorem midB : ∀ d e, (⟨0, 0, 2, d, e⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, d + 2, e⟩ := by
  intro d e
  step fm
  step fm
  step fm
  finish

/-- `d`-drain (`R3`,`R2` alternation): each round adds 1 to `a`, removes 1 from `d` and `e`. -/
theorem ddrain : ∀ n a e, (⟨a + 1, 0, 0, n, e + n⟩ : Q) [fm]⊢* ⟨a + 1 + n, 0, 0, 0, e⟩ := by
  intro n; induction n with
  | zero =>
    intro a e
    rw [show a + 1 + 0 = a + 1 from by ring, show e + 0 = e from by ring]; exists 0
  | succ n ih =>
    intro a e
    rw [show e + (n + 1) = (e + n) + 1 from by ring]
    step fm
    step fm
    apply stepStar_trans (ih (a + 1) e)
    rw [show a + 1 + 1 + n = a + 1 + (n + 1) from by ring]; finish

/-- Sub-cycle for `a ≡ 1 (mod 6)`: `C(6k+1, e) ⊢⁺ C(6k+5, e+6k+1)`. -/
theorem subA (k e : ℕ) :
    (⟨6 * k + 1, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6 * k + 5, 0, 0, 0, e + 6 * k + 1⟩ := by
  have p1 : (⟨6 * k + 1, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 6 * k + 1, 0, e + (12 * k + 2)⟩ := by
    have h := phaseA (6 * k + 1) 0 e
    rwa [show 0 + (6 * k + 1) = 6 * k + 1 from by ring,
         show e + 2 * (6 * k + 1) = e + (12 * k + 2) from by ring] at h
  have p2 : (⟨0, 0, 6 * k + 1, 0, e + (12 * k + 2)⟩ : Q) [fm]⊢*
      ⟨0, 0, 1, 6 * k, e + (12 * k + 2)⟩ := by
    have h := rounds (2 * k) 1 0 (e + (12 * k + 2))
    rwa [show 1 + 3 * (2 * k) = 6 * k + 1 from by ring,
         show 0 + 3 * (2 * k) = 6 * k from by ring] at h
  have p3 : (⟨0, 0, 1, 6 * k, e + (12 * k + 2)⟩ : Q) [fm]⊢⁺
      ⟨4, 0, 0, 6 * k + 1, e + (12 * k + 2)⟩ := midA (6 * k) (e + (12 * k + 2))
  have p4 : (⟨4, 0, 0, 6 * k + 1, e + (12 * k + 2)⟩ : Q) [fm]⊢*
      ⟨6 * k + 5, 0, 0, 0, e + 6 * k + 1⟩ := by
    have h := ddrain (6 * k + 1) 3 (e + 6 * k + 1)
    rwa [show 3 + 1 = 4 from by ring,
         show (e + 6 * k + 1) + (6 * k + 1) = e + (12 * k + 2) from by ring,
         show 3 + 1 + (6 * k + 1) = 6 * k + 5 from by ring] at h
  refine stepStar_stepPlus_stepPlus p1 ?_
  refine stepStar_stepPlus_stepPlus p2 ?_
  exact stepPlus_stepStar_stepPlus p3 p4

/-- Sub-cycle for `a ≡ 5 (mod 6)`: `C(6k+5, e) ⊢⁺ C(6k+7, e+6k+5)`. -/
theorem subB (k e : ℕ) :
    (⟨6 * k + 5, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6 * k + 7, 0, 0, 0, e + 6 * k + 5⟩ := by
  have p1 : (⟨6 * k + 5, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 6 * k + 5, 0, e + (12 * k + 10)⟩ := by
    have h := phaseA (6 * k + 5) 0 e
    rwa [show 0 + (6 * k + 5) = 6 * k + 5 from by ring,
         show e + 2 * (6 * k + 5) = e + (12 * k + 10) from by ring] at h
  have p2 : (⟨0, 0, 6 * k + 5, 0, e + (12 * k + 10)⟩ : Q) [fm]⊢*
      ⟨0, 0, 2, 6 * k + 3, e + (12 * k + 10)⟩ := by
    have h := rounds (2 * k + 1) 2 0 (e + (12 * k + 10))
    rwa [show 2 + 3 * (2 * k + 1) = 6 * k + 5 from by ring,
         show 0 + 3 * (2 * k + 1) = 6 * k + 3 from by ring] at h
  have p3 : (⟨0, 0, 2, 6 * k + 3, e + (12 * k + 10)⟩ : Q) [fm]⊢⁺
      ⟨2, 0, 0, 6 * k + 5, e + (12 * k + 10)⟩ := by
    have h := midB (6 * k + 3) (e + (12 * k + 10))
    rwa [show 6 * k + 3 + 2 = 6 * k + 5 from by ring] at h
  have p4 : (⟨2, 0, 0, 6 * k + 5, e + (12 * k + 10)⟩ : Q) [fm]⊢*
      ⟨6 * k + 7, 0, 0, 0, e + 6 * k + 5⟩ := by
    have h := ddrain (6 * k + 5) 1 (e + 6 * k + 5)
    rwa [show 1 + 1 = 2 from by ring,
         show (e + 6 * k + 5) + (6 * k + 5) = e + (12 * k + 10) from by ring,
         show 1 + 1 + (6 * k + 5) = 6 * k + 7 from by ring] at h
  refine stepStar_stepPlus_stepPlus p1 ?_
  refine stepStar_stepPlus_stepPlus p2 ?_
  exact stepPlus_stepStar_stepPlus p3 p4

/-- Full macro `C(6k+1, e) ⊢⁺ C(6(k+1)+1, e+12k+6)`. -/
theorem macroStep (k e : ℕ) :
    (⟨6 * k + 1, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6 * (k + 1) + 1, 0, 0, 0, e + (12 * k + 6)⟩ := by
  have h := stepPlus_trans (subA k e) (subB k (e + 6 * k + 1))
  rwa [show 6 * k + 7 = 6 * (k + 1) + 1 from by ring,
       show e + 6 * k + 1 + 6 * k + 5 = e + (12 * k + 6) from by ring] at h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨1, 0, 0, 0, 0⟩) (by finish)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨6 * p.1 + 1, 0, 0, 0, p.2⟩ : Q)) (0, 0)
  rintro ⟨k, e⟩
  exact ⟨(k + 1, e + (12 * k + 6)), macroStep k e⟩

end Sz23_694_unofficial_492
