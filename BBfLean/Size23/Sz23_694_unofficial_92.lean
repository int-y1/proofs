import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #92: [1/6, 25/3, 9/385, 28/5, 99/2]

Vector representation:
```
-1 -1  0  0  0
 0 -1  2  0  0
 0  2 -1 -1 -1
 2  0 -1  1  0
-1  2  0  0  1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, c, d, 0)` (registers
`a`, `b`, `e` empty). Restricting to a single residue of `c` makes the index map look
Collatz-like, but on the full family the machine advances by a clean affine map that
depends only on `c mod 3`. Every canonical macro-step decomposes into four phases:

* **Ramp** (`rampA`, `R4` repeated): moves all of `c` into `a`, `(0,0,c,d,0) ⊢* (2c,0,0,d+c,0)`.
* **`a`-drain** (`drainB`, `R5,R1,R1` rounds): every three units of `a` add one unit to `e`.
* **`a`-remainder** (`remB1`/`remB2`): converts the leftover `a ∈ {1,2}` into `c` and one more `e`.
* **`e`-drain** (`drainC`, `R3,R2,R2` rounds): each round adds three to `c` and removes one from
  each of `d`, `e`.

Writing `c = 3k+1` or `c = 3k+2`, the macro-steps are

* `(0,0,3k+1,d,0) ⊢⁺ (0,0,3(2k+1)+2, d+k, 0)`  (`macro1`)
* `(0,0,3k+2,d,0) ⊢⁺ (0,0,3(2k+3)+1, d+k, 0)`  (`macro2`)

so `c ≈ 2c` grows without bound and the residue alternates `2,1,2,1,…`, never reaching
`c ≡ 0 (mod 3)` (the only case that would halt). Hence the machine runs forever.

Author: Claude Opus 4.8
Tokens used: 122296
-/

namespace Sz23_694_unofficial_92

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- Ramp (`R4` repeated): with `b = e = 0`, all of `c` is moved into `a` while `d` grows. -/
theorem rampA : ∀ n a d, (⟨a, 0, n, d, 0⟩ : Q) [fm]⊢* ⟨a + 2 * n, 0, 0, d + n, 0⟩ := by
  intro n; induction n with
  | zero => intro a d; rw [show a + 2 * 0 = a from by ring, show d + 0 = d from by ring]; finish
  | succ n ih =>
    intro a d
    step fm
    apply stepStar_trans (ih (a + 2) (d + 1))
    rw [show a + 2 + 2 * n = a + 2 * (n + 1) from by ring,
        show d + 1 + n = d + (n + 1) from by ring]; finish

/-- `a`-drain (`R5,R1,R1` rounds): every three units of `a` add one unit to `e`. -/
theorem drainB : ∀ n a D e, (⟨a + 3 * n, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, D, e + n⟩ := by
  intro n; induction n with
  | zero => intro a D e; rw [show a + 3 * 0 = a from by ring, show e + 0 = e from by ring]; finish
  | succ n ih =>
    intro a D e
    rw [show a + 3 * (n + 1) = (a + 3 * n) + 3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a D (e + 1))
    rw [show e + 1 + n = e + (n + 1) from by ring]; finish

/-- `a`-remainder with `a = 2` (`R5,R1,R2`): leaves `c = 2` and increments `e`. -/
theorem remB2 : ∀ D e, (⟨2, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 2, D, e + 1⟩ := by
  intro D e; step fm; step fm; step fm; finish

/-- `a`-remainder with `a = 1` (`R5,R2,R2`): leaves `c = 4` and increments `e`. -/
theorem remB1 : ∀ D e, (⟨1, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 4, D, e + 1⟩ := by
  intro D e; step fm; step fm; step fm; finish

/-- `e`-drain (`R3,R2,R2` rounds): each round adds three to `c`, removes one from `d` and `e`. -/
theorem drainC : ∀ n C D, (⟨0, 0, C + 1, D + n, n⟩ : Q) [fm]⊢* ⟨0, 0, (C + 1) + 3 * n, D, 0⟩ := by
  intro n; induction n with
  | zero =>
    intro C D; rw [show D + 0 = D from by ring, show (C + 1) + 3 * 0 = C + 1 from by ring]; finish
  | succ n ih =>
    intro C D
    rw [show D + (n + 1) = (D + n) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (C + 3) D)
    rw [show C + 3 + 1 + 3 * n = C + 1 + 3 * (n + 1) from by ring]; finish

/-- Canonical advance for `c ≡ 1 (mod 3)`: `(0,0,3k+1,d,0) ⊢⁺ (0,0,3(2k+1)+2,d+k,0)`. -/
theorem macro1 (k d : ℕ) :
    (⟨0, 0, 3 * k + 1, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * (2 * k + 1) + 2, d + k, 0⟩ := by
  step fm
  apply stepStar_trans (rampA (3 * k) 2 (d + 1))
  rw [show 2 + 2 * (3 * k) = 2 + 3 * (2 * k) from by ring,
      show (d + 1) + 3 * k = d + 3 * k + 1 from by ring]
  apply stepStar_trans (drainB (2 * k) 2 (d + 3 * k + 1) 0)
  rw [show 0 + 2 * k = 2 * k from by ring]
  apply stepStar_trans (remB2 (d + 3 * k + 1) (2 * k))
  rw [show d + 3 * k + 1 = (d + k) + (2 * k + 1) from by ring]
  apply stepStar_trans (drainC (2 * k + 1) 1 (d + k))
  rw [show (1 + 1) + 3 * (2 * k + 1) = 3 * (2 * k + 1) + 2 from by ring]; finish

/-- Canonical advance for `c ≡ 2 (mod 3)`: `(0,0,3k+2,d,0) ⊢⁺ (0,0,3(2k+3)+1,d+k,0)`. -/
theorem macro2 (k d : ℕ) :
    (⟨0, 0, 3 * k + 2, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * (2 * k + 3) + 1, d + k, 0⟩ := by
  step fm
  apply stepStar_trans (rampA (3 * k + 1) 2 (d + 1))
  rw [show 2 + 2 * (3 * k + 1) = 1 + 3 * (2 * k + 1) from by ring,
      show (d + 1) + (3 * k + 1) = d + 3 * k + 2 from by ring]
  apply stepStar_trans (drainB (2 * k + 1) 1 (d + 3 * k + 2) 0)
  rw [show 0 + (2 * k + 1) = 2 * k + 1 from by ring]
  apply stepStar_trans (remB1 (d + 3 * k + 2) (2 * k + 1))
  rw [show d + 3 * k + 2 = (d + k) + (2 * k + 2) from by ring,
      show 2 * k + 1 + 1 = 2 * k + 2 from by ring]
  apply stepStar_trans (drainC (2 * k + 2) 3 (d + k))
  rw [show (3 + 1) + 3 * (2 * k + 2) = 3 * (2 * k + 3) + 1 from by ring]; finish

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩) (by execute fm 7)
  apply progress_nonhalt
    (fun q => ∃ k d, q = (⟨0, 0, 3 * k + 1, d, 0⟩ : Q) ∨ q = (⟨0, 0, 3 * k + 2, d, 0⟩ : Q))
  · rintro q ⟨k, d, rfl | rfl⟩
    · exact ⟨⟨0, 0, 3 * (2 * k + 1) + 2, d + k, 0⟩, ⟨2 * k + 1, d + k, Or.inr rfl⟩, macro1 k d⟩
    · exact ⟨⟨0, 0, 3 * (2 * k + 3) + 1, d + k, 0⟩, ⟨2 * k + 3, d + k, Or.inl rfl⟩, macro2 k d⟩
  · exact ⟨0, 0, Or.inr rfl⟩

end Sz23_694_unofficial_92
