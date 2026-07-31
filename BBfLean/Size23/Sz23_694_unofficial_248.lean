import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #248: [27/35, 25/99, 22/5, 7/11, 55/2]

Vector representation:
```
 0  3 -1 -1  0
 0 -2  2  0 -1
 1  0 -1  0  1
 0  0  0  1 -1
-1  0  1  0  1
```

This Fractran program doesn't halt.

## Orbit structure

This machine is the register-permuted twin of #242 (same rule priorities under the
relabeling `(a,b,c,d,e) ↦ (e,b,a,c,d)`). After an 8-step preamble from `c₀` the
reachable orbit lives in the "fine" canonical family `(a, b, c, 0, 0)` (registers `d`
and `e` empty). Here `a` is the steadily growing size register, `b` is a shuttle, and
`c` is a base-3 odometer. Fine states map to fine states by a total transition table:

* `b ≥ 2` (drain): `(a, b, c, 0, 0) ⊢⁺ (a+1, b-2, c+1, 0, 0)` — one `R3` then one `R2`,
  pushing one unit into `a` and `c` while draining `b` by two.
* `b ≤ 1` (conv): the accumulated `c` is run through a base-3 escalator
  (`R3`-chain, `R4`-chain, then `(R5,R1,R2,R1,R1)` super-rounds moving `3` of the
  odometer into `7` of `b`), landing on `c' ∈ {1,2,3}` chosen by `c mod 3` and
  refilling `b` while growing `a`.

## Why it does not halt

A state halts only when `a = c = e = 0` (no rule fires). Every conv branch lands on a
fine state with `c ∈ {1,2,3} ≥ 1` (including the folded `c ≡ 0 (mod 3)` reload), and the
drain step keeps `c ≥ 1`. Hence `c ≥ 1` is preserved by the whole transition table and
blocks the only halting configuration. As the table is total on the fine family with
`c ≥ 1`, `progress_nonhalt` gives an infinite run: the program never halts.

## What is proven

`nonhalt` is proven outright (no `sorry`). Phase lemmas `phaseA`/`phaseB` build
`convSetup`; `superRound`/`superC` run the base-3 escalator; `tail1`/`tail2`/`drainA0`
finish the per-residue conv macros `conv0`/`conv1`/`conv2`; `drain` handles `b ≥ 2`.

Author: Claude Opus 4.8
Tokens used: 94337
-/

namespace Sz23_694_unofficial_248

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+2, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | _ => none

/-- `R3`-chain: with `b = β < 2` (blocking `R2`) and `d = 0`, repeated `R3` moves all of
`c` into `a` (and `e`). -/
theorem phaseA : ∀ n b A E, b < 2 → (⟨A, b, n, 0, E⟩ : Q) [fm]⊢* ⟨A+n, b, 0, 0, E+n⟩ := by
  intro n
  induction n with
  | zero =>
    intro b A E _
    rw [show A+0 = A from by ring, show E+0 = E from by ring]; finish
  | succ n ih =>
    intro b A E hb
    rcases b with _ | _ | b
    · step fm
      rw [show A+(n+1) = (A+1)+n from by ring, show E+(n+1) = (E+1)+n from by ring]
      exact ih 0 (A+1) (E+1) (by omega)
    · step fm
      rw [show A+(n+1) = (A+1)+n from by ring, show E+(n+1) = (E+1)+n from by ring]
      exact ih 1 (A+1) (E+1) (by omega)
    · omega

/-- `R4`-chain: with `c = 0` and `b = β < 2`, repeated `R4` moves all of `e` into `d`. -/
theorem phaseB : ∀ n b C E, b < 2 → (⟨E, b, 0, C, n⟩ : Q) [fm]⊢* ⟨E, b, 0, C+n, 0⟩ := by
  intro n
  induction n with
  | zero =>
    intro b C E _
    rw [show C+0 = C from by ring]; finish
  | succ n ih =>
    intro b C E hb
    rcases b with _ | _ | b
    · step fm
      rw [show C+(n+1) = (C+1)+n from by ring]
      exact ih 0 (C+1) E (by omega)
    · step fm
      rw [show C+(n+1) = (C+1)+n from by ring]
      exact ih 1 (C+1) E (by omega)
    · omega

/-- Setup for conv: `R3`-chain then `R4`-chain moves all of `c` into `d`. -/
theorem convSetup : ∀ n b E, b < 2 → (⟨E, b, n, 0, 0⟩ : Q) [fm]⊢* ⟨E+n, b, 0, n, 0⟩ := by
  intro n b E hb
  apply stepStar_trans (phaseA n b E 0 hb)
  rw [show (0:ℕ)+n = n from by ring]
  have h := phaseB n b 0 (E+n) hb
  rw [show (0:ℕ)+n = n from by ring] at h
  exact h

/-- One escalator super-round `(R5,R1,R2,R1,R1)`: consumes `3` of `d`, produces `7` of
`b`, and spends one unit of `a`. Works for any `b`. -/
theorem superRound : ∀ C B e, (⟨e+1, B, 0, C+3, 0⟩ : Q) [fm]⊢* ⟨e, B+7, 0, C, 0⟩ := by
  intro C B e
  rcases B with _ | _ | B <;> execute fm 5

/-- `q` escalator super-rounds: `(e+q, B, 0, 3q+C, 0) ⊢* (e, B+7q, 0, C, 0)`. -/
theorem superC : ∀ q C B e, (⟨e+q, B, 0, 3*q+C, 0⟩ : Q) [fm]⊢* ⟨e, B+7*q, 0, C, 0⟩ := by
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

/-- Conv tail with `d = 1` left over `(R5,R1,R2)`: lands on `c' = 2`. -/
theorem tail1 : ∀ B e, (⟨e+1, B, 0, 1, 0⟩ : Q) [fm]⊢⁺ ⟨e, B+1, 2, 0, 0⟩ := by
  intro B e
  rcases B with _ | _ | B <;> execute fm 3

/-- Conv tail with `d = 2` left over `(R5,R1,R2,R1)`: lands on `c' = 1`. -/
theorem tail2 : ∀ B e, (⟨e+1, B, 0, 2, 0⟩ : Q) [fm]⊢⁺ ⟨e, B+4, 1, 0, 0⟩ := by
  intro B e
  rcases B with _ | _ | B <;> execute fm 4

/-- `c = 0` reload `(R5,R2)`: after the `c ≡ 0 (mod 3)` conv would land on `c = 0`, one
reload restores `c = 3`. -/
theorem drainA0 : ∀ B E, (⟨E+1, B+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨E, B, 3, 0, 0⟩ := by
  intro B E
  execute fm 2

/-- Drain step for `b ≥ 2` `(R3,R2)`: `(a, b, c, 0, 0) ⊢⁺ (a+1, b-2, c+1, 0, 0)`. -/
theorem drain : ∀ a b e, (⟨e, b+2, a+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨e+1, b, a+2, 0, 0⟩ := by
  intro a b e
  execute fm 2

/-- Conv for `c = 3(k+1)` `(c ≡ 0 mod 3)`: reloads to `c' = 3`. -/
theorem conv0 : ∀ k b e, b < 2 → (⟨e, b, 3*k+3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨e+2*k+1, 7*k+5+b, 3, 0, 0⟩ := by
  intro k b e hb
  apply stepStar_stepPlus_stepPlus (convSetup (3*k+3) b e hb)
  rw [show e+(3*k+3) = (e+2*k+2)+(k+1) from by ring]
  rw [show (3*k+3 : ℕ) = 3*(k+1)+0 from by ring]
  apply stepStar_stepPlus_stepPlus (superC (k+1) 0 b (e+2*k+2))
  have h := drainA0 (b+7*k+5) (e+2*k+1)
  rw [show (b+7*k+5)+2 = b+7*(k+1) from by ring, show (e+2*k+1)+1 = e+2*k+2 from by ring,
      show b+7*k+5 = 7*k+5+b from by ring] at h
  exact h

/-- Conv for `c = 3q+1` `(c ≡ 1 mod 3)`: lands on `c' = 2`. -/
theorem conv1 : ∀ q b e, b < 2 → (⟨e, b, 3*q+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨e+2*q, 7*q+1+b, 2, 0, 0⟩ := by
  intro q b e hb
  apply stepStar_stepPlus_stepPlus (convSetup (3*q+1) b e hb)
  rw [show e+(3*q+1) = (e+2*q+1)+q from by ring]
  apply stepStar_stepPlus_stepPlus (superC q 1 b (e+2*q+1))
  have h := tail1 (b+7*q) (e+2*q)
  rw [show (b+7*q)+1 = 7*q+1+b from by ring] at h
  exact h

/-- Conv for `c = 3q+2` `(c ≡ 2 mod 3)`: lands on `c' = 1`. -/
theorem conv2 : ∀ q b e, b < 2 → (⟨e, b, 3*q+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨e+2*q+1, 7*q+4+b, 1, 0, 0⟩ := by
  intro q b e hb
  apply stepStar_stepPlus_stepPlus (convSetup (3*q+2) b e hb)
  rw [show e+(3*q+2) = (e+2*q+2)+q from by ring]
  apply stepStar_stepPlus_stepPlus (superC q 2 b (e+2*q+2))
  have h := tail2 (b+7*q) (e+2*q+1)
  rw [show (e+2*q+1)+1 = e+2*q+2 from by ring, show (b+7*q)+4 = 7*q+4+b from by ring] at h
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 4, 1, 0, 0⟩ : Q)) (by execute fm 8)
  apply progress_nonhalt (fun q => ∃ a b e, q = (⟨e, b, a+1, 0, 0⟩ : Q))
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
  · exact ⟨0, 4, 0, rfl⟩

end Sz23_694_unofficial_248
