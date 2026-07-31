import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #468: [7/15, 1/21, 66/7, 3/4, 25/11, 7/2]

Vector representation:
```
 0 -1 -1  1  0
 0 -1  0 -1  0
 1  1  0 -1  1
-2  1  0  0  0
 0  0  2  0 -1
-1  0  0  1  0
```

This Fractran program doesn't halt.

This machine is the register-conjugate of #217 under swapping registers `a`
and `d`; the six rules keep the same priority order and the induced dynamics
are identical. The canonical family is `(1,0,C,0,0)` (register `c = C` is the
"size"). One macro-step maps `C` to `C'` by an affine base-8 odometer with
ratio `7/4`: writing `C = 8k + r`, `8k ↦ 14k+6`, `8k+2 ↦ 14k+8`,
`8k+4 ↦ 14k+10`, `8k+6 ↦ 14k+12`. Every one of these outputs is **even**, so —
since the orbit starts at the even value `C = 6` — the size register stays even
forever. The machine only ever halts from a canonical `C ≡ 5 (mod 8)` (an odd
value); because an even `C` never becomes odd, that halting residue is never
reached and the program runs forever, with `C` growing by a factor `≈ 7/4` per
macro-step. Each macro decomposes into an up-chain (`R3,(R1,R3)^C`) moving `C`
into `a,e`, an `R4` halving of `a` into `b`, an `R5,R1,R1,R2,R2` bulk `b`-drain,
a short residue-specific tail, and an `R5` drain refilling `c = 2·e`.

Author: Claude
Tokens used: 69010
-/

namespace Sz23_694_unofficial_468

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b+1, c, d, e+1⟩
  | ⟨a+2, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Up-chain (`R1,R3` repeated): each unit of `c` is consumed to grow `a` and `e`. -/
theorem A1 : ∀ c d e, (⟨d, 1, c, 0, e⟩ : Q) [fm]⊢* ⟨d + c, 1, 0, 0, e + c⟩ := by
  intro c
  induction c with
  | zero => intro d e; rw [show d + 0 = d from by ring, show e + 0 = e from by ring]; finish
  | succ c ih =>
    intro d e
    step fm
    step fm
    apply stepStar_trans (ih (d + 1) (e + 1))
    rw [show (d + 1) + c = d + (c + 1) from by ring, show (e + 1) + c = e + (c + 1) from by ring]
    finish

/-- Up phase: `R6` kicks off, then `R3` and the up-chain move all of `c` into `a,e`. -/
theorem phaseA : ∀ C, (⟨1, 0, C, 0, 0⟩ : Q) [fm]⊢⁺ ⟨C + 1, 1, 0, 0, C + 1⟩ := by
  intro C
  step fm
  step fm
  have h := A1 C 1 1
  rw [show (C + 1 : ℕ) = 1 + C from by ring]
  exact h

/-- `a`-drain (`R4` repeated): halves `a` into `b`, finishing with `a = 1`. -/
theorem bdrain : ∀ j b e, (⟨1 + 2 * j, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨1, b + j, 0, 0, e⟩ := by
  intro j
  induction j with
  | zero => intro b e; rw [show 1 + 2 * 0 = 1 from by ring, show b + 0 = b from by ring]; finish
  | succ j ih =>
    intro b e
    rw [show 1 + 2 * (j + 1) = (1 + 2 * j) + 2 from by ring]
    step fm
    apply stepStar_trans (ih (b + 1) e)
    rw [show (b + 1) + j = b + (j + 1) from by ring]
    finish

/-- Bulk `b`-drain super-round (`R5,R1,R1,R2,R2`): each round removes 4 from `b`
and 1 from `e`. -/
theorem bulk : ∀ i b e, (⟨1, b + 4 * i, 0, 0, e + i⟩ : Q) [fm]⊢* ⟨1, b, 0, 0, e⟩ := by
  intro i
  induction i with
  | zero => intro b e; rw [show b + 4 * 0 = b from by ring, show e + 0 = e from by ring]; finish
  | succ i ih =>
    intro b e
    rw [show b + 4 * (i + 1) = (b + 4 * i) + 4 from by ring,
        show e + (i + 1) = (e + i) + 1 from by ring]
    step fm
    step fm
    step fm
    step fm
    step fm
    exact ih b e

/-- Escalator drain (`R5` repeated): all of `e` is moved into `c` at rate 2. -/
theorem drain : ∀ E c, (⟨1, 0, c, 0, E⟩ : Q) [fm]⊢* ⟨1, 0, c + 2 * E, 0, 0⟩ := by
  intro E
  induction E with
  | zero => intro c; rw [show c + 2 * 0 = c from by ring]; finish
  | succ E ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c + 2))
    rw [show (c + 2) + 2 * E = c + 2 * (E + 1) from by ring]
    finish

/-- Tail for residue `b = 1` (fixed sequence, `e` grows by 2). -/
theorem tail1 : ∀ E, (⟨1, 1, 0, 0, E + 1⟩ : Q) [fm]⊢* ⟨1, 0, 0, 0, E + 3⟩ := by
  intro E
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Tail for residue `b = 2` (fixed sequence, `e` grows by 1). -/
theorem tail2 : ∀ E, (⟨1, 2, 0, 0, E + 1⟩ : Q) [fm]⊢* ⟨1, 0, 0, 0, E + 2⟩ := by
  intro E
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm
  finish

/-- Tail for residue `b = 3` (fixed sequence, `e` unchanged). -/
theorem tail3 : ∀ E, (⟨1, 3, 0, 0, E + 1⟩ : Q) [fm]⊢* ⟨1, 0, 0, 0, E + 1⟩ := by
  intro E
  step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm
  finish

/-- Canonical advance for `C ≡ 0 (mod 8)`: `8k ↦ 14k+6`. -/
theorem macro0 (k : ℕ) : (⟨1, 0, 8 * k, 0, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 14 * k + 6, 0, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (phaseA (8 * k))
  have hB := bdrain (4 * k) 1 ((8 * k) + 1)
  rw [show (1 + 2 * (4 * k) : ℕ) = (8 * k) + 1 from by ring] at hB
  apply stepStar_trans hB
  have hK := bulk k 1 (7 * k + 1)
  rw [show (1 + 4 * k : ℕ) = 1 + (4 * k) from by ring,
      show ((7 * k + 1) + k : ℕ) = (8 * k) + 1 from by ring] at hK
  apply stepStar_trans hK
  have hT := tail1 (7 * k)
  rw [show ((7 * k) + 1 : ℕ) = 7 * k + 1 from by ring] at hT
  apply stepStar_trans hT
  have hD := drain (7 * k + 3) 0
  rw [show (0 + 2 * (7 * k + 3) : ℕ) = 14 * k + 6 from by ring] at hD
  exact hD

/-- Canonical advance for `C ≡ 2 (mod 8)`: `8k+2 ↦ 14k+8`. -/
theorem macro2 (k : ℕ) : (⟨1, 0, 8 * k + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 14 * k + 8, 0, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (phaseA (8 * k + 2))
  have hB := bdrain (4 * k + 1) 1 ((8 * k + 2) + 1)
  rw [show (1 + 2 * (4 * k + 1) : ℕ) = (8 * k + 2) + 1 from by ring] at hB
  apply stepStar_trans hB
  have hK := bulk k 2 (7 * k + 3)
  rw [show (2 + 4 * k : ℕ) = 1 + (4 * k + 1) from by ring,
      show ((7 * k + 3) + k : ℕ) = (8 * k + 2) + 1 from by ring] at hK
  apply stepStar_trans hK
  have hT := tail2 (7 * k + 2)
  rw [show ((7 * k + 2) + 1 : ℕ) = 7 * k + 3 from by ring] at hT
  apply stepStar_trans hT
  have hD := drain (7 * k + 4) 0
  rw [show ((7 * k + 2) + 2 : ℕ) = 7 * k + 4 from by ring,
      show (0 + 2 * (7 * k + 4) : ℕ) = 14 * k + 8 from by ring] at hD
  exact hD

/-- Canonical advance for `C ≡ 4 (mod 8)`: `8k+4 ↦ 14k+10`. -/
theorem macro4 (k : ℕ) : (⟨1, 0, 8 * k + 4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 14 * k + 10, 0, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (phaseA (8 * k + 4))
  have hB := bdrain (4 * k + 2) 1 ((8 * k + 4) + 1)
  rw [show (1 + 2 * (4 * k + 2) : ℕ) = (8 * k + 4) + 1 from by ring] at hB
  apply stepStar_trans hB
  have hK := bulk k 3 (7 * k + 5)
  rw [show (3 + 4 * k : ℕ) = 1 + (4 * k + 2) from by ring,
      show ((7 * k + 5) + k : ℕ) = (8 * k + 4) + 1 from by ring] at hK
  apply stepStar_trans hK
  have hT := tail3 (7 * k + 4)
  rw [show ((7 * k + 4) + 1 : ℕ) = 7 * k + 5 from by ring] at hT
  apply stepStar_trans hT
  have hD := drain (7 * k + 5) 0
  rw [show (0 + 2 * (7 * k + 5) : ℕ) = 14 * k + 10 from by ring] at hD
  exact hD

/-- Canonical advance for `C ≡ 6 (mod 8)`: `8k+6 ↦ 14k+12`. -/
theorem macro6 (k : ℕ) : (⟨1, 0, 8 * k + 6, 0, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 14 * k + 12, 0, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (phaseA (8 * k + 6))
  have hB := bdrain (4 * k + 3) 1 ((8 * k + 6) + 1)
  rw [show (1 + 2 * (4 * k + 3) : ℕ) = (8 * k + 6) + 1 from by ring] at hB
  apply stepStar_trans hB
  have hK := bulk (k + 1) 0 (7 * k + 6)
  rw [show (0 + 4 * (k + 1) : ℕ) = 1 + (4 * k + 3) from by ring,
      show ((7 * k + 6) + (k + 1) : ℕ) = (8 * k + 6) + 1 from by ring] at hK
  apply stepStar_trans hK
  have hD := drain (7 * k + 6) 0
  rw [show (0 + 2 * (7 * k + 6) : ℕ) = 14 * k + 12 from by ring] at hD
  exact hD

/-- Every even canonical `(1,0,C,0,0)` with `C ≥ 2` advances to another such state. -/
theorem advance (C : ℕ) (h2 : 2 ≤ C) (he : C % 2 = 0) :
    ∃ C', 2 ≤ C' ∧ C' % 2 = 0 ∧ (⟨1, 0, C, 0, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, C', 0, 0⟩ := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 8 ∧ C = 8 * k + j :=
    ⟨C / 8, C % 8, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod C 8).symm⟩
  interval_cases j
  · exact ⟨14 * k + 6, by omega, by omega, macro0 k⟩
  · exfalso; omega
  · exact ⟨14 * k + 8, by omega, by omega, macro2 k⟩
  · exfalso; omega
  · exact ⟨14 * k + 10, by omega, by omega, macro4 k⟩
  · exfalso; omega
  · exact ⟨14 * k + 12, by omega, by omega, macro6 k⟩
  · exfalso; omega

/-- Opening: `c₀` reaches the first canonical state `(1,0,6,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨1, 0, 6, 0, 0⟩ : Q) := by
  execute fm 28

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ C, 2 ≤ C ∧ C % 2 = 0 ∧ q = (⟨1, 0, C, 0, 0⟩ : Q))
  · rintro q ⟨C, h2, he, rfl⟩
    obtain ⟨C', h2', he', htr⟩ := advance C h2 he
    exact ⟨⟨1, 0, C', 0, 0⟩, ⟨C', h2', he', rfl⟩, htr⟩
  · exact ⟨6, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_468
