import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #242: [27/10, 4/63, 77/2, 5/7, 14/11]

Vector representation:
```
-1  3 -1  0  0
 2 -2  0 -1  0
-1  0  0  1  1
 0  0  1 -1  0
 1  0  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit lives in the "fine" canonical family `(a, b, 0, 0, e)` (registers
`c` and `d` empty). A state halts only when `a = d = e = 0` (no rule fires); since
every fine state on the orbit keeps `a ≥ 1`, halting is impossible. Fine states map to
fine states by a total transition table:

* `b ≥ 2` (drain): `(a, b, 0, 0, e) ⊢⁺ (a+1, b-2, 0, 0, e+1)` — one `R3` then one `R2`,
  conserving `2a + b` while pushing one unit into `e`.
* `b ≤ 1` (conv): the accumulated `a` is drained back into `b` in a base-3 escalator
  (`R3`-chain, `R4`-chain, then `(R5,R1,R2,R1,R1)` super-rounds moving `3` of `a` into
  `7` of `b`), leaving `a' ∈ {0,1,2}` chosen by `(a+1) mod 3` and refilling `b`.

So `a` runs a base-3 "multiply-ish" odometer while `b` shuttles between the two phases
and `e` steadily accumulates.

## Why it does not halt

Every conv branch lands on a fine state with `a ≥ 1` (`a' ∈ {1,2,3}` including the
folded `a=0` `R5,R2` reload for the `(a+1) ≡ 0 (mod 3)` case), and the drain step keeps
`a ≥ 1`. Hence `a ≥ 1` is preserved by the whole transition table, and `a ≥ 1` blocks
the only halting configuration. As the table is total on the fine family with `a ≥ 1`,
`progress_nonhalt` gives an infinite run: the program never halts.

## What is proven

`nonhalt` is proven outright (no `sorry`). Phase lemmas `phaseA`/`phaseB` build
`convSetup`; `superRound`/`superC` run the base-3 escalator; `tail1`/`tail2`/`drainA0`
finish the per-residue conv macros `conv0`/`conv1`/`conv2`; `drain` handles `b ≥ 2`.

Author: Claude Opus 4.8
Tokens used: 120949
-/

namespace Sz23_694_unofficial_242

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+2, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-- `R3`-chain: with `b = β < 2` (blocking `R2`) and `c = 0`, repeated `R3` moves all of
`a` into `d` (and `e`). -/
theorem phaseA : ∀ n β A e, β < 2 → (⟨n, β, 0, A, e⟩ : Q) [fm]⊢* ⟨0, β, 0, A+n, e+n⟩ := by
  intro n
  induction n with
  | zero =>
    intro β A e _
    rw [show A+0 = A from by ring, show e+0 = e from by ring]; finish
  | succ n ih =>
    intro β A e hβ
    rcases β with _ | _ | β
    · step fm
      rw [show A+(n+1) = (A+1)+n from by ring, show e+(n+1) = (e+1)+n from by ring]
      exact ih 0 (A+1) (e+1) (by omega)
    · step fm
      rw [show A+(n+1) = (A+1)+n from by ring, show e+(n+1) = (e+1)+n from by ring]
      exact ih 1 (A+1) (e+1) (by omega)
    · omega

/-- `R4`-chain: with `a = 0` and `b = β < 2`, repeated `R4` moves all of `d` into `c`. -/
theorem phaseB : ∀ n β C e, β < 2 → (⟨0, β, C, n, e⟩ : Q) [fm]⊢* ⟨0, β, C+n, 0, e⟩ := by
  intro n
  induction n with
  | zero =>
    intro β C e _
    rw [show C+0 = C from by ring]; finish
  | succ n ih =>
    intro β C e hβ
    rcases β with _ | _ | β
    · step fm
      rw [show C+(n+1) = (C+1)+n from by ring]
      exact ih 0 (C+1) e (by omega)
    · step fm
      rw [show C+(n+1) = (C+1)+n from by ring]
      exact ih 1 (C+1) e (by omega)
    · omega

/-- Setup for conv: `R3`-chain then `R4`-chain moves all of `a` into `c`. -/
theorem convSetup : ∀ n β e, β < 2 → (⟨n, β, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, β, n, 0, e+n⟩ := by
  intro n β e hβ
  apply stepStar_trans (phaseA n β 0 e hβ)
  rw [show (0:ℕ)+n = n from by ring]
  have h := phaseB n β 0 (e+n) hβ
  rw [show (0:ℕ)+n = n from by ring] at h
  exact h

/-- One escalator super-round `(R5,R1,R2,R1,R1)`: consumes `3` of `c`, produces `7` of
`b`, and spends one unit of `e`. Works for any `b`. -/
theorem superRound : ∀ C B e, (⟨0, B, C+3, 0, e+1⟩ : Q) [fm]⊢* ⟨0, B+7, C, 0, e⟩ := by
  intro C B e
  rcases B with _ | _ | B <;> execute fm 5

/-- `q` escalator super-rounds: `(0, B, 3q+C, 0, e+q) ⊢* (0, B+7q, C, 0, e)`. -/
theorem superC : ∀ q C B e, (⟨0, B, 3*q+C, 0, e+q⟩ : Q) [fm]⊢* ⟨0, B+7*q, C, 0, e⟩ := by
  intro q
  induction q with
  | zero =>
    intro C B e
    rw [show 3*0+C = C from by ring, show e+0 = e from by ring, show B+7*0 = B from by ring]
    finish
  | succ q ih =>
    intro C B e
    rw [show 3*(q+1)+C = (3*q+C)+3 from by ring, show e+(q+1) = (e+q)+1 from by ring]
    apply stepStar_trans (superRound (3*q+C) B (e+q))
    rw [show B+7*(q+1) = (B+7)+7*q from by ring]
    exact ih C (B+7) e

/-- Conv tail with `c = 1` left over `(R5,R1,R2)`: lands on `a' = 2`. -/
theorem tail1 : ∀ B e, (⟨0, B, 1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨2, B+1, 0, 0, e⟩ := by
  intro B e
  rcases B with _ | _ | B <;> execute fm 3

/-- Conv tail with `c = 2` left over `(R5,R1,R2,R1)`: lands on `a' = 1`. -/
theorem tail2 : ∀ B e, (⟨0, B, 2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨1, B+4, 0, 0, e⟩ := by
  intro B e
  rcases B with _ | _ | B <;> execute fm 4

/-- `a = 0` reload `(R5,R2)`: after the `(a+1) ≡ 0 (mod 3)` conv lands on `a = 0`, one
reload restores `a = 3`. -/
theorem drainA0 : ∀ B E, (⟨0, B+2, 0, 0, E+1⟩ : Q) [fm]⊢⁺ ⟨3, B, 0, 0, E⟩ := by
  intro B E
  execute fm 2

/-- Drain step for `b ≥ 2` `(R3,R2)`: `(a, b, 0, 0, e) ⊢⁺ (a+1, b-2, 0, 0, e+1)`. -/
theorem drain : ∀ a b e, (⟨a+1, b+2, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨a+2, b, 0, 0, e+1⟩ := by
  intro a b e
  execute fm 2

/-- Conv for `(a+1) = 3(k+1)` `((a+1) ≡ 0 mod 3)`: reloads to `a' = 3`. -/
theorem conv0 : ∀ k β e, β < 2 → (⟨3*k+3, β, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨3, 7*k+5+β, 0, 0, e+2*k+1⟩ := by
  intro k β e hβ
  apply stepStar_stepPlus_stepPlus (convSetup (3*k+3) β e hβ)
  rw [show e+(3*k+3) = (e+2*k+2)+(k+1) from by ring]
  rw [show (3*k+3 : ℕ) = 3*(k+1)+0 from by ring]
  apply stepStar_stepPlus_stepPlus (superC (k+1) 0 β (e+2*k+2))
  have h := drainA0 (β+7*k+5) (e+2*k+1)
  rw [show (β+7*k+5)+2 = β+7*(k+1) from by ring, show (e+2*k+1)+1 = e+2*k+2 from by ring,
      show β+7*k+5 = 7*k+5+β from by ring] at h
  exact h

/-- Conv for `(a+1) = 3q+1` `((a+1) ≡ 1 mod 3)`: lands on `a' = 2`. -/
theorem conv1 : ∀ q β e, β < 2 → (⟨3*q+1, β, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨2, 7*q+1+β, 0, 0, e+2*q⟩ := by
  intro q β e hβ
  apply stepStar_stepPlus_stepPlus (convSetup (3*q+1) β e hβ)
  rw [show e+(3*q+1) = (e+2*q+1)+q from by ring]
  apply stepStar_stepPlus_stepPlus (superC q 1 β (e+2*q+1))
  have h := tail1 (β+7*q) (e+2*q)
  rw [show (β+7*q)+1 = 7*q+1+β from by ring] at h
  exact h

/-- Conv for `(a+1) = 3q+2` `((a+1) ≡ 2 mod 3)`: lands on `a' = 1`. -/
theorem conv2 : ∀ q β e, β < 2 → (⟨3*q+2, β, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨1, 7*q+4+β, 0, 0, e+2*q+1⟩ := by
  intro q β e hβ
  apply stepStar_stepPlus_stepPlus (convSetup (3*q+2) β e hβ)
  rw [show e+(3*q+2) = (e+2*q+2)+q from by ring]
  apply stepStar_stepPlus_stepPlus (superC q 2 β (e+2*q+2))
  have h := tail2 (β+7*q) (e+2*q+1)
  rw [show (e+2*q+1)+1 = e+2*q+2 from by ring, show (β+7*q)+4 = 7*q+4+β from by ring] at h
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fun q => ∃ a b e, q = (⟨a+1, b, 0, 0, e⟩ : Q))
  · rintro q ⟨a, b, e, rfl⟩
    rcases b with _ | _ | b
    · obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, a = 3*k ∨ a = 3*k+1 ∨ a = 3*k+2 := ⟨a/3, by omega⟩
      · refine ⟨_, ?_, conv1 k 0 e (by omega)⟩; exact ⟨1, 7*k+1+0, e+2*k, rfl⟩
      · refine ⟨_, ?_, conv2 k 0 e (by omega)⟩; exact ⟨0, 7*k+4+0, e+2*k+1, rfl⟩
      · refine ⟨_, ?_, conv0 k 0 e (by omega)⟩; exact ⟨2, 7*k+5+0, e+2*k+1, rfl⟩
    · obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, a = 3*k ∨ a = 3*k+1 ∨ a = 3*k+2 := ⟨a/3, by omega⟩
      · refine ⟨_, ?_, conv1 k 1 e (by omega)⟩; exact ⟨1, 7*k+1+1, e+2*k, rfl⟩
      · refine ⟨_, ?_, conv2 k 1 e (by omega)⟩; exact ⟨0, 7*k+4+1, e+2*k+1, rfl⟩
      · refine ⟨_, ?_, conv0 k 1 e (by omega)⟩; exact ⟨2, 7*k+5+1, e+2*k+1, rfl⟩
    · refine ⟨_, ?_, drain a b e⟩; exact ⟨a+1, b, e+1, rfl⟩
  · exact ⟨0, 0, 0, rfl⟩

end Sz23_694_unofficial_242
