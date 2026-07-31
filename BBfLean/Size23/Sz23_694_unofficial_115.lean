import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #115: [1/6, 625/2, 2/385, 21/5, 44/3]

Vector representation:
```
-1 -1  0  0  0
-1  0  4  0  0
 1  0 -1 -1 -1
 0  1 -1  1  0
 2 -1  0  0  1
```

This Fractran program doesn't halt.

The reachable orbit returns to canonical states `(0, 0, C, D, 0)` and each macro is
built from three phases: an `R4` ramp `(0,0,C,D,0) ⊢* (0,C,0,C+D,0)`, a `b`-drain
whose `R5,R1,R1` super-rounds turn `C` into `⌈C/3⌉` units of `e` (with an `R2` tail
refilling `c`), and an `R2,R3` `c`-drain that empties `e` back into `C` and `D`.
The size register `C` obeys a clean base-3 map: from `C ≡ 1 (mod 3)` it goes to
`C+10 (≡ 2)`, and from `C ≡ 2` it goes to `C+5 (≡ 1)`, so the reachable orbit
alternates strictly between residues `1` and `2 (mod 3)` and never reaches
`C ≡ 0 (mod 3)`, the only residue that would halt. Composing the two macros gives a
single autonomous family `(k,D) ⊢⁺ (k+5, D+4k+7)` on `C = 3k+1`, which grows forever.

Author: Claude Code (Opus 4.8)
Tokens used: 124618
-/

namespace Sz23_694_unofficial_115

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+4, d, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | _ => none

/-- Ramp phase (`R4`): with `a = e = 0`, each step moves one unit of `c` into `b`
and `d`. -/
theorem ramp : ∀ n b d, (⟨0, b, n, d, 0⟩ : Q) [fm]⊢* ⟨0, b + n, 0, d + n, 0⟩ := by
  intro n
  induction' n with n ih <;> intro b d
  · finish
  · step fm
    apply stepStar_trans (ih (b + 1) (d + 1))
    ring_nf
    finish

/-- `b`-drain super-round (`R1,R1,R5`): from `a = 2` each round removes `3` from `b`
and adds one unit of `e`. -/
theorem super : ∀ j r DD e, (⟨2, 3 * j + r, 0, DD, e⟩ : Q) [fm]⊢* ⟨2, r, 0, DD, e + j⟩ := by
  intro j
  induction' j with j ih <;> intro r DD e
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 3 * (j + 1) + r = (3 * j + r + 2) + 1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih r DD (e + 1))
    ring_nf
    finish

/-- `c`-drain phase (`R3,R2`): each pair moves one unit of `e` (and one of `d`) into
`c` with net `c += 3`. -/
theorem cdrain : ∀ e c d, (⟨0, 0, c + 1, d + e, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 1 + 3 * e, d, 0⟩ := by
  intro e
  induction' e with e ih <;> intro c d
  · ring_nf; finish
  · rw [show d + (e + 1) = (d + e) + 1 from by ring]
    step fm
    step fm
    apply stepStar_trans (ih (c + 3) d)
    ring_nf
    finish

/-- Macro for `C ≡ 1 (mod 3)`: `(0,0,3k+1,D,0) ⊢⁺ (0,0,3k+11,D+2k,0)`. -/
theorem macro1 (k D : ℕ) :
    (⟨0, 0, 3 * k + 1, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * k + 11, D + 2 * k, 0⟩ := by
  have h1 : (⟨0, 0, 3 * k + 1, D, 0⟩ : Q) [fm]⊢* ⟨0, 3 * k + 1, 0, D + 3 * k + 1, 0⟩ := by
    have h := ramp (3 * k + 1) 0 D
    rwa [show (0 : ℕ) + (3 * k + 1) = 3 * k + 1 from by ring,
         show D + (3 * k + 1) = D + 3 * k + 1 from by ring] at h
  have h2 : (⟨0, 3 * k + 1, 0, D + 3 * k + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 8, D + 3 * k + 1, 1 + k⟩ := by
    step fm
    apply stepStar_trans (super k 0 (D + 3 * k + 1) 1)
    step fm
    step fm
    finish
  have h3 : (⟨0, 0, 8, D + 3 * k + 1, 1 + k⟩ : Q) [fm]⊢* ⟨0, 0, 3 * k + 11, D + 2 * k, 0⟩ := by
    have h := cdrain (1 + k) 7 (D + 2 * k)
    rwa [show (D + 2 * k) + (1 + k) = D + 3 * k + 1 from by ring,
         show (7 : ℕ) + 1 + 3 * (1 + k) = 3 * k + 11 from by ring,
         show (7 : ℕ) + 1 = 8 from by ring] at h
  exact stepStar_stepPlus_stepPlus h1 (stepPlus_stepStar_stepPlus h2 h3)

/-- Macro for `C ≡ 2 (mod 3)`: `(0,0,3k+2,D,0) ⊢⁺ (0,0,3k+7,D+2k+1,0)`. -/
theorem macro2 (k D : ℕ) :
    (⟨0, 0, 3 * k + 2, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * k + 7, D + 2 * k + 1, 0⟩ := by
  have h1 : (⟨0, 0, 3 * k + 2, D, 0⟩ : Q) [fm]⊢* ⟨0, 3 * k + 2, 0, D + 3 * k + 2, 0⟩ := by
    have h := ramp (3 * k + 2) 0 D
    rwa [show (0 : ℕ) + (3 * k + 2) = 3 * k + 2 from by ring,
         show D + (3 * k + 2) = D + 3 * k + 2 from by ring] at h
  have h2 : (⟨0, 3 * k + 2, 0, D + 3 * k + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4, D + 3 * k + 2, 1 + k⟩ := by
    step fm
    apply stepStar_trans (super k 1 (D + 3 * k + 2) 1)
    step fm
    step fm
    finish
  have h3 : (⟨0, 0, 4, D + 3 * k + 2, 1 + k⟩ : Q) [fm]⊢* ⟨0, 0, 3 * k + 7, D + 2 * k + 1, 0⟩ := by
    have h := cdrain (1 + k) 3 (D + 2 * k + 1)
    rwa [show (D + 2 * k + 1) + (1 + k) = D + 3 * k + 2 from by ring,
         show (3 : ℕ) + 1 + 3 * (1 + k) = 3 * k + 7 from by ring,
         show (3 : ℕ) + 1 = 4 from by ring] at h
  exact stepStar_stepPlus_stepPlus h1 (stepPlus_stepStar_stepPlus h2 h3)

/-- Full autonomous macro on `C = 3k+1`: `(k,D) ⊢⁺ (k+5, D+4k+7)`. -/
theorem macroFull (k D : ℕ) :
    (⟨0, 0, 3 * k + 1, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * (k + 5) + 1, D + 4 * k + 7, 0⟩ := by
  have hA := macro1 k D
  have hB := macro2 (k + 3) (D + 2 * k)
  rw [show 3 * (k + 3) + 2 = 3 * k + 11 from by ring] at hB
  have h := stepPlus_trans hA hB
  rwa [show 3 * (k + 3) + 7 = 3 * (k + 5) + 1 from by ring,
       show (D + 2 * k) + 2 * (k + 3) + 1 = D + 4 * k + 7 from by ring] at h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 4, 0, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 3 * p.1 + 1, p.2, 0⟩ : Q)) (1, 0)
  intro p
  exact ⟨(p.1 + 5, p.2 + 4 * p.1 + 7), macroFull p.1 p.2⟩

end Sz23_694_unofficial_115
