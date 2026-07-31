import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #236: [25/63, 22/7, 539/10, 3/11, 35/2]

Vector representation:
```
 0 -2  2 -1  0
 1  0  0 -1  1
-1  0 -1  2  1
 0  1  0  0 -1
-1  0  1  1  0
```

This Fractran program does NOT halt.

## Orbit structure

The registers `(a,b,c,d,e)` track the primes `(2,3,5,7,11)`. The reachable orbit
runs through the canonical family `(a, b, 0, 0, 0)` (registers `c, d, e` empty),
and the machine can only halt in a state with `a = d = e = 0`. On the canonical
family the machine advances by a clean affine macro that depends only on `b mod 4`:

* `a' = a + 1 + ⌊b/2⌋`
* `b' = 4 + 5·⌊b/2⌋ + (b mod 2)`

so `4·a' - b' = 4·a - ⌈b/2⌉`. Hence the region `4·a ≥ b + 3` is closed under the
macro, the size register `a` grows by a factor `≈ 5/2` on every step, and `a`
never reaches `0`: the machine runs forever.

## Proof structure

Each canonical macro-step `(a,b,0,0,0) ⊢⁺ (a',b',0,0,0)` decomposes into reusable
phase lemmas:

* **`openPhase`** (`R5,R1`): `(a+1, b+2, 0,0,0) ⊢⁺ (a, b, 3, 0, 0)`.
* **`unpackChain`** (`R3,R1,R1` super-rounds): moves `b` into `c` in blocks of `4`.
* **`repackChain0`/`repackChain1`** (`R3,R2,R2` super-rounds): drains `c` back into
  `a` and `e`, with the leftover register `b ∈ {0,1}` riding along.
* **`drainChain`** (`R4` repeated): drains `e` into `b`.

`macroS0`…`macroS3` assemble these into the canonical advance for each residue
`b mod 4`, `advance` dispatches on `b mod 4`, and `progress_nonhalt` turns the
covered transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 186134
-/

namespace Sz23_694_unofficial_236

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | _ => none

/-- Opening (`R5` then `R1`): `(a+1, b+2, 0,0,0) ⊢⁺ (a, b, 3, 0, 0)`. -/
theorem openPhase (a b : ℕ) : (⟨a+1, b+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a, b, 3, 0, 0⟩ := by
  step fm; step fm; finish

/-- Unpack super-round chain (`R3,R1,R1` repeated): each round moves four units of
`b` into `c` (three net), spending one unit of `a`. -/
theorem unpackChain : ∀ k a Y e r,
    (⟨a+k, 4*k+r, Y+1, 0, e⟩ : Q) [fm]⊢* ⟨a, r, Y+1+3*k, 0, e+k⟩ := by
  intro k; induction k with
  | zero =>
    intro a Y e r
    rw [show a+0 = a from by ring, show 4*0+r = r from by ring,
      show Y+1+3*0 = Y+1 from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a Y e r
    rw [show a+(k+1) = (a+k)+1 from by ring, show 4*(k+1)+r = (4*k+r)+4 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (Y+3) (e+1) r)
    rw [show Y+1+3*(k+1) = (Y+3)+1+3*k from by ring,
      show e+(k+1) = (e+1)+k from by ring]; finish

/-- Repack super-round chain (`R3,R2,R2` repeated) with leftover `b = 0`: each round
moves one unit of `c` into `a`, producing three units of `e`. -/
theorem repackChain0 : ∀ C A e,
    (⟨A+1, 0, C, 0, e⟩ : Q) [fm]⊢* ⟨A+1+C, 0, 0, 0, e+3*C⟩ := by
  intro C; induction C with
  | zero =>
    intro A e
    rw [show A+1+0 = A+1 from by ring, show e+3*0 = e from by ring]; finish
  | succ C ih =>
    intro A e
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) (e+3))
    rw [show A+1+(C+1) = (A+1)+1+C from by ring,
      show e+3*(C+1) = (e+3)+3*C from by ring]; finish

/-- Repack super-round chain (`R3,R2,R2` repeated) with leftover `b = 1`. -/
theorem repackChain1 : ∀ C A e,
    (⟨A+1, 1, C, 0, e⟩ : Q) [fm]⊢* ⟨A+1+C, 1, 0, 0, e+3*C⟩ := by
  intro C; induction C with
  | zero =>
    intro A e
    rw [show A+1+0 = A+1 from by ring, show e+3*0 = e from by ring]; finish
  | succ C ih =>
    intro A e
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) (e+3))
    rw [show A+1+(C+1) = (A+1)+1+C from by ring,
      show e+3*(C+1) = (e+3)+3*C from by ring]; finish

/-- Drain (`R4` repeated): moves all of `e` into `b`. -/
theorem drainChain : ∀ e A b,
    (⟨A, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨A, b+e, 0, 0, 0⟩ := by
  intro e; induction e with
  | zero => intro A b; rw [show b+0 = b from by ring]; finish
  | succ e ih =>
    intro A b
    rcases A with _ | A <;>
    · step fm
      apply stepStar_trans (ih _ (b+1))
      rw [show b+1+e = b+(e+1) from by ring]; finish

/-- Canonical advance for `b ≡ 2 (mod 4)`: `(a, 4j+2, 0,0,0) ⊢⁺ (3j+t+4, 10j+9, 0,0,0)`
where `a = j+t+2`. -/
theorem macroS2 (j t : ℕ) :
    (⟨j+t+2, 4*j+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*j+t+4, 10*j+9, 0, 0, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (openPhase (j+t+1) (4*j))
  rw [show j+t+1 = (t+1)+j from by ring]
  apply stepStar_trans (unpackChain j (t+1) 2 0 0)
  rw [show (⟨t+1, 0, 2+1+3*j, 0, 0+j⟩ : Q) = ⟨t+1, 0, 3*j+3, 0, j⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (repackChain0 (3*j+3) t j)
  rw [show (⟨t+1+(3*j+3), 0, 0, 0, j+3*(3*j+3)⟩ : Q) = ⟨3*j+t+4, 0, 0, 0, 10*j+9⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (drainChain (10*j+9) (3*j+t+4) 0)
  rw [show (0:ℕ)+(10*j+9) = 10*j+9 from by ring]; finish

/-- Canonical advance for `b ≡ 3 (mod 4)`: `(a, 4j+3, 0,0,0) ⊢⁺ (3j+t+4, 10j+10, 0,0,0)`
where `a = j+t+2`. -/
theorem macroS3 (j t : ℕ) :
    (⟨j+t+2, 4*j+3, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*j+t+4, 10*j+10, 0, 0, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (openPhase (j+t+1) (4*j+1))
  rw [show j+t+1 = (t+1)+j from by ring]
  apply stepStar_trans (unpackChain j (t+1) 2 0 1)
  rw [show (⟨t+1, 1, 2+1+3*j, 0, 0+j⟩ : Q) = ⟨t+1, 1, 3*j+3, 0, j⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (repackChain1 (3*j+3) t j)
  rw [show (⟨t+1+(3*j+3), 1, 0, 0, j+3*(3*j+3)⟩ : Q) = ⟨3*j+t+4, 1, 0, 0, 10*j+9⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (drainChain (10*j+9) (3*j+t+4) 1)
  rw [show (1:ℕ)+(10*j+9) = 10*j+10 from by ring]; finish

/-- Canonical advance for `b ≡ 0 (mod 4)`: `(a, 4J+4, 0,0,0) ⊢⁺ (3J+t+5, 10J+14, 0,0,0)`
where `a = J+t+2`. -/
theorem macroS0 (J t : ℕ) :
    (⟨J+t+2, 4*J+4, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*J+t+5, 10*J+14, 0, 0, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (openPhase (J+t+1) (4*J+2))
  rw [show J+t+1 = (t+1)+J from by ring]
  apply stepStar_trans (unpackChain J (t+1) 2 0 2)
  rw [show (⟨t+1, 2, 2+1+3*J, 0, 0+J⟩ : Q) = ⟨t+1, 2, 3*J+3, 0, J⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  step fm; step fm; step fm
  apply stepStar_trans (repackChain0 (3*J+4) t (J+2))
  rw [show (⟨t+1+(3*J+4), 0, 0, 0, (J+2)+3*(3*J+4)⟩ : Q) = ⟨3*J+t+5, 0, 0, 0, 10*J+14⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (drainChain (10*J+14) (3*J+t+5) 0)
  rw [show (0:ℕ)+(10*J+14) = 10*J+14 from by ring]; finish

/-- Canonical advance for `b ≡ 1 (mod 4)`: `(a, 4J+5, 0,0,0) ⊢⁺ (3J+t+5, 10J+15, 0,0,0)`
where `a = J+t+2`. -/
theorem macroS1 (J t : ℕ) :
    (⟨J+t+2, 4*J+5, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*J+t+5, 10*J+15, 0, 0, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (openPhase (J+t+1) (4*J+3))
  rw [show J+t+1 = (t+1)+J from by ring]
  apply stepStar_trans (unpackChain J (t+1) 2 0 3)
  rw [show (⟨t+1, 3, 2+1+3*J, 0, 0+J⟩ : Q) = ⟨t+1, 3, 3*J+3, 0, J⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  step fm; step fm; step fm
  apply stepStar_trans (repackChain1 (3*J+4) t (J+2))
  rw [show (⟨t+1+(3*J+4), 1, 0, 0, (J+2)+3*(3*J+4)⟩ : Q) = ⟨3*J+t+5, 1, 0, 0, 10*J+14⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (drainChain (10*J+14) (3*J+t+5) 1)
  rw [show (1:ℕ)+(10*J+14) = 10*J+15 from by ring]; finish

/-- Every canonical state `(a,b,0,0,0)` with `4a ≥ b+3` and `b ≥ 1` advances to
another such canonical state. -/
theorem advance (a b : ℕ) (hab : 4*a ≥ b+3) (hb : b ≥ 4) :
    ∃ a' b', 4*a' ≥ b'+3 ∧ b' ≥ 4 ∧ (⟨a, b, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a', b', 0, 0, 0⟩ := by
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 4 ∧ b = 4*q + s :=
    ⟨b / 4, b % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod b 4).symm⟩
  interval_cases s
  · -- s = 0 : b = 4q, q ≥ 1
    obtain ⟨J, rfl⟩ : ∃ J, q = J+1 := ⟨q-1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, a = J+t+2 := ⟨a-(J+2), by omega⟩
    rw [show 4*(J+1)+0 = 4*J+4 from by ring]
    exact ⟨3*J+t+5, 10*J+14, by omega, by omega, macroS0 J t⟩
  · -- s = 1 : b = 4q+1, q ≥ 1
    obtain ⟨J, rfl⟩ : ∃ J, q = J+1 := ⟨q-1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, a = J+t+2 := ⟨a-(J+2), by omega⟩
    rw [show 4*(J+1)+1 = 4*J+5 from by ring]
    exact ⟨3*J+t+5, 10*J+15, by omega, by omega, macroS1 J t⟩
  · -- s = 2 : b = 4q+2
    obtain ⟨t, rfl⟩ : ∃ t, a = q+t+2 := ⟨a-(q+2), by omega⟩
    exact ⟨3*q+t+4, 10*q+9, by omega, by omega, macroS2 q t⟩
  · -- s = 3 : b = 4q+3
    obtain ⟨t, rfl⟩ : ∃ t, a = q+t+2 := ⟨a-(q+2), by omega⟩
    exact ⟨3*q+t+4, 10*q+10, by omega, by omega, macroS3 q t⟩

/-- Opening: `c₀` reaches the first canonical state `(2,4,0,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 4, 0, 0, 0⟩ : Q) := by
  execute fm 9

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ a b, 4*a ≥ b+3 ∧ b ≥ 4 ∧ q = (⟨a, b, 0, 0, 0⟩ : Q))
  · rintro q ⟨a, b, hab, hb, rfl⟩
    obtain ⟨a', b', hab', hb', htr⟩ := advance a b hab hb
    exact ⟨⟨a', b', 0, 0, 0⟩, ⟨a', b', hab', hb', rfl⟩, htr⟩
  · exact ⟨2, 4, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_236
