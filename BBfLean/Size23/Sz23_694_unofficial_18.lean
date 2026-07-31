import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #18: [1/15, 343/3, 6/77, 5/343, 363/2]

Vector representation:
```
 0 -1 -1  0  0
 0 -1  0  3  0
 1  1  0 -1 -1
 0  0  1 -3  0
-1  1  0  0  2
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(a, 0, 0, d, 0)`
(registers `b`, `c`, `e` empty). Restricted to a fixed residue of `d` the index
map is Collatz-like, but on the full family the machine advances by a clean affine
map that depends only on `d mod 3`. Writing `d = 3·q + r`, every canonical state
with `3·a ≥ d + 3` and `d ≥ 15` steps to another canonical state:

* `r = 0`: `(a, 3q) ↦ (a + q + 1, 4q + 7)`,
* `r = 1`: `(a, 3q+1) ↦ (a + q, 4q + 1)`,
* `r = 2`: `(a, 3q+2) ↦ (a + q - 1, 4q - 5)`.

The invariant `3·a ≥ d + 3 ∧ d ≥ 15` is preserved by all three cases (in
particular `d ≥ 15` forces `q ≥ 5`, so the `r = 2` branch never collapses), and
`d` never shrinks below `15`, so the machine runs forever.

## Proof structure

Each canonical macro-step `(a,0,0,d,0) ⊢⁺ (a',0,0,d',0)` decomposes into phases:

* **`cfill`** (`R4` repeated): moves `d` into `c`, leaving `d = r`.
* **prefix rounds** (`R5,R1` then `R3,R1` a residue-dependent number of times):
  consumes the leftover `d = r`.
* **`drain0`** (`R5,R1` repeated): drains the rest of `c` into `e`.
* **`phase3`** (`R5,R2` then the `R3,R2` growth chain): refills `d`.

`macro0`/`macro1`/`macro2` assemble these for `d mod 3 ∈ {0,1,2}`, `advance`
dispatches on `d mod 3`, and `progress_nonhalt` turns the covered transition
table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 191406
-/

namespace Sz23_694_unofficial_18

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b+1, c, d, e⟩
  | ⟨a, b, c, d+3, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+2⟩
  | _ => none

/-- `c`-fill (`R4` repeated): with `b = e = 0`, every three units of `d` become one
unit of `c`. -/
theorem cfill : ∀ q a c r, (⟨a, 0, c, 3 * q + r, 0⟩ : Q) [fm]⊢* ⟨a, 0, c + q, r, 0⟩ := by
  intro q
  induction q with
  | zero =>
    intro a c r
    rw [show (c + 0 : ℕ) = c from by ring, show (3 * 0 + r : ℕ) = r from by ring]; finish
  | succ q ih =>
    intro a c r
    rw [show (3 * (q + 1) + r : ℕ) = (3 * q + r) + 3 from by ring]
    step fm
    apply stepStar_trans (ih a (c + 1) r)
    rw [show (c + 1) + q = c + (q + 1) from by ring]; finish

/-- Pure drain super-round (`R5,R1`): each round spends one unit of `a` and one
unit of `c`, adding two units to `e`. -/
theorem drain0 : ∀ q a e, (⟨a + q, 0, q, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e + 2 * q⟩ := by
  intro q
  induction q with
  | zero => intro a e; finish
  | succ q ih =>
    intro a e
    step fm; step fm
    apply stepStar_trans (ih a (e + 2))
    rw [show (e + 2) + 2 * q = e + 2 * (q + 1) from by ring]; finish

/-- Growth chain (`R3,R2` repeated): each unit of `e` is consumed to grow `a` and
`d`. -/
theorem grow : ∀ e a d, (⟨a, 0, 0, d + 1, e⟩ : Q) [fm]⊢* ⟨a + e, 0, 0, d + 1 + 2 * e, 0⟩ := by
  intro e
  induction e with
  | zero => intro a d; finish
  | succ e ih =>
    intro a d
    step fm; step fm
    rw [show (d + 3 : ℕ) = (d + 2) + 1 from by ring]
    apply stepStar_trans (ih (a + 1) (d + 2))
    rw [show (a + 1) + e = a + (e + 1) from by ring,
      show (d + 2) + 1 + 2 * e = d + 1 + 2 * (e + 1) from by ring]; finish

/-- Refill phase (`R5,R2` then the growth chain): from an empty `d`, all of `e`
is turned into fresh `d`. -/
theorem phase3 : ∀ A E, (⟨A + 1, 0, 0, 0, E⟩ : Q) [fm]⊢⁺ ⟨A + E + 2, 0, 0, 2 * E + 7, 0⟩ := by
  intro A E
  step fm; step fm
  rw [show (3 : ℕ) = 2 + 1 from by ring]
  apply stepStar_trans (grow (E + 2) A 2)
  rw [show A + (E + 2) = A + E + 2 from by ring,
    show 2 + 1 + 2 * (E + 2) = 2 * E + 7 from by ring]; finish

/-- Canonical advance for `d ≡ 0 (mod 3)`: `(a, 3q) ↦ (a+q+1, 4q+7)`. -/
theorem macro0 : ∀ q m, (⟨q + 1 + m, 0, 0, 3 * q, 0⟩ : Q) [fm]⊢⁺ ⟨2 * q + 2 + m, 0, 0, 4 * q + 7, 0⟩ := by
  intro q m
  rw [show (3 * q : ℕ) = 3 * q + 0 from by ring]
  apply stepStar_stepPlus_stepPlus (cfill q (q + 1 + m) 0 0)
  rw [show (0 + q : ℕ) = q from by ring, show (q + 1 + m : ℕ) = (1 + m) + q from by ring]
  apply stepStar_stepPlus_stepPlus (drain0 q (1 + m) 0)
  rw [show (0 + 2 * q : ℕ) = 2 * q from by ring, show (1 + m : ℕ) = m + 1 from by ring,
    show (2 * q + 2 + m : ℕ) = m + 2 * q + 2 from by ring, show (4 * q + 7 : ℕ) = 2 * (2 * q) + 7 from by ring]
  exact phase3 m (2 * q)

/-- Canonical advance for `d ≡ 1 (mod 3)`, written `d = 3n+7`: `(a, 3n+7) ↦ (a+n+2, 4n+9)`. -/
theorem macro1 : ∀ n m, (⟨m + n + 3, 0, 0, 3 * n + 7, 0⟩ : Q) [fm]⊢⁺ ⟨m + 2 * n + 5, 0, 0, 4 * n + 9, 0⟩ := by
  intro n m
  rw [show (3 * n + 7 : ℕ) = 3 * (n + 2) + 1 from by ring]
  apply stepStar_stepPlus_stepPlus (cfill (n + 2) (m + n + 3) 0 1)
  rw [show (0 + (n + 2) : ℕ) = n + 2 from by ring]
  step fm; step fm; step fm; step fm
  rw [show (m + n + 3 : ℕ) = (m + 3) + n from by ring]
  apply stepStar_trans (drain0 n (m + 3) 1)
  rw [show (m + 3 : ℕ) = (m + 2) + 1 from by ring,
    show (m + 2 * n + 5 : ℕ) = (m + 2) + (1 + 2 * n) + 2 from by ring,
    show (4 * n + 9 : ℕ) = 2 * (1 + 2 * n) + 7 from by ring]
  exact stepPlus_stepStar (phase3 (m + 2) (1 + 2 * n))

/-- Canonical advance for `d ≡ 2 (mod 3)`, written `d = 3n+11`: `(a, 3n+11) ↦ (a+n+2, 4n+7)`. -/
theorem macro2 : ∀ n m, (⟨m + n + 4, 0, 0, 3 * n + 11, 0⟩ : Q) [fm]⊢⁺ ⟨m + 2 * n + 6, 0, 0, 4 * n + 7, 0⟩ := by
  intro n m
  rw [show (3 * n + 11 : ℕ) = 3 * (n + 3) + 2 from by ring]
  apply stepStar_stepPlus_stepPlus (cfill (n + 3) (m + n + 4) 0 2)
  rw [show (0 + (n + 3) : ℕ) = n + 3 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  rw [show (m + n + 5 : ℕ) = (m + 5) + n from by ring]
  apply stepStar_trans (drain0 n (m + 5) 0)
  rw [show (0 + 2 * n : ℕ) = 2 * n from by ring, show (m + 5 : ℕ) = (m + 4) + 1 from by ring,
    show (m + 2 * n + 6 : ℕ) = (m + 4) + (2 * n) + 2 from by ring,
    show (4 * n + 7 : ℕ) = 2 * (2 * n) + 7 from by ring]
  exact stepPlus_stepStar (phase3 (m + 4) (2 * n))

/-- Every canonical state `(a,0,0,d,0)` with `3·a ≥ d+3` and `d ≥ 15` advances to
another such canonical state. -/
theorem advance (a d : ℕ) (ha : d + 3 ≤ 3 * a) (hd : 15 ≤ d) :
    ∃ a' d', d' + 3 ≤ 3 * a' ∧ 15 ≤ d' ∧ (⟨a, 0, 0, d, 0⟩ : Q) [fm]⊢⁺ ⟨a', 0, 0, d', 0⟩ := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ d = 3 * q + r :=
    ⟨d / 3, d % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod d 3).symm⟩
  interval_cases r
  · obtain ⟨m, rfl⟩ : ∃ m, a = q + 1 + m := ⟨a - (q + 1), by omega⟩
    refine ⟨2 * q + 2 + m, 4 * q + 7, by omega, by omega, ?_⟩
    rw [show (3 * q + 0 : ℕ) = 3 * q from by ring]
    exact macro0 q m
  · obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, a = (n + 2) + 1 + m := ⟨a - ((n + 2) + 1), by omega⟩
    refine ⟨m + 2 * n + 5, 4 * n + 9, by omega, by omega, ?_⟩
    rw [show (3 * (n + 2) + 1 : ℕ) = 3 * n + 7 from by ring,
      show ((n + 2) + 1 + m : ℕ) = m + n + 3 from by ring]
    exact macro1 n m
  · obtain ⟨n, rfl⟩ : ∃ n, q = n + 3 := ⟨q - 3, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, a = (n + 3) + 1 + m := ⟨a - ((n + 3) + 1), by omega⟩
    refine ⟨m + 2 * n + 6, 4 * n + 7, by omega, by omega, ?_⟩
    rw [show (3 * (n + 3) + 2 : ℕ) = 3 * n + 11 from by ring,
      show ((n + 3) + 1 + m : ℕ) = m + n + 4 from by ring]
    exact macro2 n m

/-- Opening: `c₀` reaches the first canonical state `(8,0,0,19,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨8, 0, 0, 19, 0⟩ : Q) := by execute fm 47

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ a d, d + 3 ≤ 3 * a ∧ 15 ≤ d ∧ q = (⟨a, 0, 0, d, 0⟩ : Q))
  · rintro q ⟨a, d, ha, hd, rfl⟩
    obtain ⟨a', d', ha', hd', htr⟩ := advance a d ha hd
    exact ⟨⟨a', 0, 0, d', 0⟩, ⟨a', d', ha', hd', rfl⟩, htr⟩
  · exact ⟨8, 19, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_18
