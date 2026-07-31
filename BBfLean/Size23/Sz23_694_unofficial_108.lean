import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #108: [1/6, 4/35, 25/2, 99/5, 245/33]

Vector representation:
```
-1 -1  0  0  0
 2  0 -1 -1  0
-1  0  2  0  0
 0  2 -1  0  1
 0 -1  1  2 -1
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the orbit visits the canonical "peaks"
`(0,0,C,0,E)` (only `c` and the accumulator `e` nonzero). From a peak a fully
understood cascade runs and lands on the next peak, doubling `c`:

* an `R4`-drain empties `c` into `b`, giving `(0,2C,0,0,E+C)`;
* a super-round `R5,R2,R1,R1` repeatedly removes `(3,1)` from `(b,e)` and adds `1`
  to `d`, running until `b` drops below `3` (register `b` always empties before
  `e`, since `E+C > 2C/3`);
* a short residue tail selected by `C mod 3` plus a `(c,d)`-drain preserving the
  invariant `2a+c+3d` lands on the next peak.

The induced peak map is the clean odometer `C ↦ 2C+3` when `C ≡ 1 (mod 3)` and
`C ↦ 2C+6` when `C ≡ 2 (mod 3)`; `C` is always `≡ 1` or `2 (mod 3)`, never `0`, so
the two macros cover every reachable class and the orbit grows forever
(`2, 10, 23, 52, 107, 220, 443, …`).  Non-halting is proved with the predicate
`P = {(0,0,3k+1,0,E)} ∪ {(0,0,3k+2,0,E)}`, closed under `⊢⁺` by the two peak
macros, with `c₀` bootstrapping to the peak `(0,0,2,0,0)`.

Author: Claude Opus 4.8
Tokens used: 162355
-/

namespace Sz23_694_unofficial_108

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d+2, e⟩
  | _ => none

/-- Phase 1 (`R4` repeated): empties `c` into `b`, `(0,b,n,0,e) ⊢* (0,b+2n,0,0,e+n)`. -/
theorem phase1 : ∀ n b e, (⟨0, b, n, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 2 * n, 0, 0, e + n⟩ := by
  intro n
  induction n with
  | zero =>
    intro b e
    rw [show b + 2 * 0 = b from by ring, show e + 0 = e from by ring]; finish
  | succ n' ih =>
    intro b e
    have s1 : (⟨0, b, n' + 1, 0, e⟩ : Q) [fm]⊢ ⟨0, b + 2, n', 0, e + 1⟩ := by cases b <;> rfl
    apply stepStar_trans (step_stepStar s1)
    have h := ih (b + 2) (e + 1)
    rw [show (b + 2) + 2 * n' = b + 2 * (n' + 1) from by ring,
        show (e + 1) + n' = e + (n' + 1) from by ring] at h
    exact h

/-- One super-round `R5,R2,R1,R1`: `(0,B+3,0,d,e+1) ⊢⁺ (0,B,0,d+1,e)`. -/
theorem roundLemma : ∀ B d e, (⟨0, B + 3, 0, d, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, B, 0, d + 1, e⟩ := by
  intro B d e; execute fm 4

/-- Phase 2 (`m` super-rounds): `(0,b0+3m,0,d,e+m) ⊢* (0,b0,0,d+m,e)`. -/
theorem phase2 : ∀ m b0 d e, (⟨0, b0 + 3 * m, 0, d, e + m⟩ : Q) [fm]⊢* ⟨0, b0, 0, d + m, e⟩ := by
  intro m
  induction m with
  | zero =>
    intro b0 d e
    rw [show b0 + 3 * 0 = b0 from by ring, show d + 0 = d from by ring,
        show e + 0 = e from by ring]; finish
  | succ m' ih =>
    intro b0 d e
    rw [show b0 + 3 * (m' + 1) = (b0 + 3 * m') + 3 from by ring,
        show e + (m' + 1) = (e + m') + 1 from by ring,
        show d + (m' + 1) = (d + 1) + m' from by ring]
    exact stepStar_trans (stepPlus_stepStar (roundLemma (b0 + 3 * m') d (e + m'))) (ih b0 (d + 1) e)

/-- Tail for `C ≡ 2 (mod 3)`: `(0,2,0,D,e+1) ⊢⁺ (0,0,2,D+1,e)`. -/
theorem tailR2 (D e : ℕ) : (⟨0, 2, 0, D, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, D + 1, e⟩ := by
  execute fm 4

/-- Tail for `C ≡ 1 (mod 3)`: `(0,1,0,D,e+1) ⊢⁺ (0,0,1,D+2,e)`. -/
theorem tailR1 (D e : ℕ) : (⟨0, 1, 0, D, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, D + 2, e⟩ := by
  execute fm 1

/-- `R3`-chain: with `b=c'=d=0`, `(a,0,c,0,e) ⊢* (0,0,c+2a,0,e)`. -/
theorem chainR3 : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * a, 0, e⟩ := by
  intro a
  induction a with
  | zero =>
    intro c e
    rw [show c + 2 * 0 = c from by ring]; finish
  | succ a' ih =>
    intro c e
    have s1 : (⟨a' + 1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a', 0, c + 2, 0, e⟩ := by cases c <;> rfl
    apply stepStar_trans (step_stepStar s1)
    have h := ih (c + 2) e
    rw [show (c + 2) + 2 * a' = c + 2 * (a' + 1) from by ring] at h
    exact h

/-- `(c,d)`-drain, preserving `2a+c+3d`: `(a,0,c,d,e) ⊢* (0,0,2a+c+3d,0,e)`. -/
theorem drain : ∀ d a c e, 0 < a + c → (⟨a, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + c + 3 * d, 0, e⟩ := by
  intro d
  induction d with
  | zero =>
    intro a c e _
    have h := chainR3 a c e
    rw [show c + 2 * a = 2 * a + c from by ring] at h
    exact h
  | succ d' ih =>
    intro a c e hac
    rcases c with _ | c'
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have s1 : (⟨a' + 1, 0, 0, d' + 1, e⟩ : Q) [fm]⊢ ⟨a', 0, 2, d' + 1, e⟩ := rfl
      have s2 : (⟨a', 0, 2, d' + 1, e⟩ : Q) [fm]⊢ ⟨a' + 2, 0, 1, d', e⟩ := by cases a' <;> rfl
      apply stepStar_trans (step_stepStar s1)
      apply stepStar_trans (step_stepStar s2)
      have h := ih (a' + 2) 1 e (by omega)
      rw [show 2 * (a' + 2) + 1 + 3 * d' = 2 * (a' + 1) + 3 * (d' + 1) from by ring] at h
      exact h
    · have s1 : (⟨a, 0, c' + 1, d' + 1, e⟩ : Q) [fm]⊢ ⟨a + 2, 0, c', d', e⟩ := by cases a <;> rfl
      apply stepStar_trans (step_stepStar s1)
      have h := ih (a + 2) c' e (by omega)
      rw [show 2 * (a + 2) + c' + 3 * d' = 2 * a + (c' + 1) + 3 * (d' + 1) from by ring] at h
      exact h

/-- Peak macro for `C = 3k+1`: `(0,0,3k+1,0,E) ⊢⁺ (0,0,3(2k+1)+2,0,E+k)`. -/
theorem macroF1 (k E : ℕ) :
    (⟨0, 0, 3 * k + 1, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * (2 * k + 1) + 2, 0, E + k⟩ := by
  have h1 := phase1 (3 * k + 1) 0 E
  rw [show (0 : ℕ) + 2 * (3 * k + 1) = 2 + 3 * (2 * k) from by ring,
      show E + (3 * k + 1) = (E + k + 1) + 2 * k from by ring] at h1
  have h2 := phase2 (2 * k) 2 0 (E + k + 1)
  rw [show (0 : ℕ) + 2 * k = 2 * k from by ring] at h2
  have h3 := tailR2 (2 * k) (E + k)
  have h4 := drain (2 * k + 1) 0 2 (E + k) (by omega)
  rw [show 2 * 0 + 2 + 3 * (2 * k + 1) = 3 * (2 * k + 1) + 2 from by ring] at h4
  refine stepStar_stepPlus_stepPlus h1 ?_
  refine stepStar_stepPlus_stepPlus h2 ?_
  exact stepPlus_stepStar_stepPlus h3 h4

/-- Peak macro for `C = 3k+2`: `(0,0,3k+2,0,E) ⊢⁺ (0,0,3(2k+3)+1,0,E+k)`. -/
theorem macroF2 (k E : ℕ) :
    (⟨0, 0, 3 * k + 2, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * (2 * k + 3) + 1, 0, E + k⟩ := by
  have h1 := phase1 (3 * k + 2) 0 E
  rw [show (0 : ℕ) + 2 * (3 * k + 2) = 1 + 3 * (2 * k + 1) from by ring,
      show E + (3 * k + 2) = (E + k + 1) + (2 * k + 1) from by ring] at h1
  have h2 := phase2 (2 * k + 1) 1 0 (E + k + 1)
  rw [show (0 : ℕ) + (2 * k + 1) = 2 * k + 1 from by ring] at h2
  have h3 := tailR1 (2 * k + 1) (E + k)
  have h4 := drain ((2 * k + 1) + 2) 0 1 (E + k) (by omega)
  rw [show 2 * 0 + 1 + 3 * ((2 * k + 1) + 2) = 3 * (2 * k + 3) + 1 from by ring] at h4
  refine stepStar_stepPlus_stepPlus h1 ?_
  refine stepStar_stepPlus_stepPlus h2 ?_
  exact stepPlus_stepStar_stepPlus h3 h4

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩) (by execute fm 1)
  apply progress_nonhalt
    (P := fun q => (∃ k E, q = (⟨0, 0, 3 * k + 1, 0, E⟩ : Q)) ∨
      (∃ k E, q = (⟨0, 0, 3 * k + 2, 0, E⟩ : Q)))
  · rintro q (⟨k, E, rfl⟩ | ⟨k, E, rfl⟩)
    · exact ⟨_, Or.inr ⟨2 * k + 1, E + k, rfl⟩, macroF1 k E⟩
    · exact ⟨_, Or.inl ⟨2 * k + 3, E + k, rfl⟩, macroF2 k E⟩
  · exact Or.inr ⟨0, 0, rfl⟩

end Sz23_694_unofficial_108
