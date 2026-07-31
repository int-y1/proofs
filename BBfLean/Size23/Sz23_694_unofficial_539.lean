import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #539: [7/30, 8/77, 33/2, 25/11, 22/5]

Vector representation:
```
-1 -1 -1  1  0
 3  0  0 -1 -1
-1  1  0  0  1
 0  0  2  0 -1
 1  0 -1  0  1
```

This Fractran program doesn't halt.

## Orbit structure

This machine is in the same family as the Cryptid #131 (it is the fraction-order
"twin" of #534), but the reordering flips a rule priority, and that turns out to make
it cleanly non-halting. The orbit runs through a canonical family `(0, b, 0, 0, e)`
with a growing "size" register `b` and a "counter" register `e`. Each canonical state
maps to the next through three phases:

* **phase A** (`R4`, repeated `e` times): unfold the counter into register `c`,
  reaching `(0, b, 2e, 0, 0)`.
* **the drain** (`R5,R1,R2,R1,R1,R1` super-rounds, then a short residue finish):
  divide the mass `b + 2e` held in registers `b` and `c` by `3`, depositing the
  quotient in register `d` and leaving `(0, 0, r, D, 1)` with `r + 3D = b + 2e`.
  Crucially the counter register `e` is restored to exactly `1` at the end of every
  drain — it never accumulates and never runs out.
* **the tail** (`R2,R3,R1` then `R2,R3` then `R3` super-rounds): grow register `b`
  back up, reaching the next canonical state `(0, b + 2e, 0, 0, r + 2D + 1)`.

Composing the three phases, the size register follows the exact clean map
`b ↦ b + 2e`, while the counter becomes `e ↦ r + 2D + 1 ≥ 1`.

## Why it does not halt

A halt could only occur at a dead state `(0, b, 0, d, 0)`, i.e. when the counter `e`
reaches `0`. But the drain always re-seeds the counter to `1` (the "+1" in the map
above), so every canonical state has counter `≥ 1`. The invariant
`b` odd `∧ 5b + 9 ≤ 8e` is preserved by the cyclic map and keeps the machine inside
the regime where the clean drain applies; register `b` stays odd forever, so the
drain only ever bottoms out at `b ∈ {1, 3}`. Hence the orbit cycles through canonical
states forever and the program never halts.

## What is proven

* `phaseA`, `blockRound`, `finish1`, `finish3` : the drain building blocks.
* `drainGen` : the complete drain, by strong induction on the (odd) size, covering
  all reachable residues and always landing on `(0, 0, r, D, 1)` with `r + 3D` equal
  to the incoming mass.
* `tailT1`, `tailT2`, `tailT3` : the tail super-round loops.
* `cycle` : the canonical → next-canonical macro with the counter kept `≥ 1`.
* `nonhalt` : `¬halts fm c₀`, via `progress_nonhalt` over the regime invariant.

Author: Claude
Tokens used: 188684
-/

namespace Sz23_694_unofficial_539

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | _ => none

/-- Phase A (`R4`, repeated `a` times): unfold the counter (register `e`) into the
    size-scratch register `c`, two units per counter unit. -/
theorem phaseA (b : ℕ) : ∀ a c, ((0, b, c, 0, a) : Q) [fm]⊢* (0, b, c + 2 * a, 0, 0) := by
  intro a
  induction a with
  | zero => intro c; rw [show c + 2 * 0 = c from by ring]; finish
  | succ a ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c + 2))
    rw [show c + 2 * (a + 1) = c + 2 + 2 * a from by ring]; finish

/-- Drain super-round (`R5,R1,R2,R1,R1,R1`): remove `4` from register `b` and `5`
    from register `c`, adding `3` to register `d`. Valid for all values thanks to the
    `+4/+5` offsets. -/
theorem blockRound (b c D : ℕ) :
    ((0, b + 4, c + 5, D, 0) : Q) [fm]⊢⁺ (0, b, c, D + 3, 0) := by
  execute fm 6

/-- Residue finish for size residue `1` (`R5,R1`): spend the last size unit and seed
    the counter (register `e`) to `1`. -/
theorem finish1 (c D : ℕ) : ((0, 1, c + 2, D, 0) : Q) [fm]⊢⁺ (0, 0, c, D + 1, 1) := by
  execute fm 2

/-- Residue finish for size residue `3` (`R5,R1,R2,R1,R1,R3,R2,R1,R3,R1`): spend the
    last three size units, adding `3` to register `d` and seeding the counter to `1`. -/
theorem finish3 (c D : ℕ) : ((0, 3, c + 6, D, 0) : Q) [fm]⊢⁺ (0, 0, c, D + 3, 1) := by
  execute fm 10

/-- The complete drain. From `(0, b, c, D0, 0)` with `b` odd and `5b + 9 ≤ 4c` the
    machine reaches the tail-start `(0, 0, r, D', 1)` for some residue `r` and
    exponent `D'` with `r + 3D' = b + c + 3·D0` (mass conservation) and `D' ≥ 1`. The
    counter register `e` is seeded to exactly `1`. -/
theorem drainGen : ∀ b, b % 2 = 1 → ∀ c D0, 5 * b + 9 ≤ 4 * c →
    ∃ r D', ((0, b, c, D0, 0) : Q) [fm]⊢⁺ (0, 0, r, D', 1) ∧
      r + 3 * D' = b + c + 3 * D0 ∧ 1 ≤ D' := by
  intro b
  induction' b using Nat.strongRecOn with b IH
  intro hodd c D0 hpc
  rcases b with _ | _ | _ | _ | _ | b'
  · exact absurd hodd (by decide)
  · -- b = 1
    obtain ⟨cc, rfl⟩ : ∃ cc, c = cc + 2 := ⟨c - 2, by omega⟩
    exact ⟨cc, D0 + 1, finish1 cc D0, by omega, by omega⟩
  · exact absurd hodd (by decide)
  · -- b = 3
    obtain ⟨cc, rfl⟩ : ∃ cc, c = cc + 6 := ⟨c - 6, by omega⟩
    exact ⟨cc, D0 + 3, finish3 cc D0, by omega, by omega⟩
  · exact absurd hodd (by decide)
  · -- b = b' + 5 : peel one blockRound, then recurse on b' + 1
    obtain ⟨cc, rfl⟩ : ∃ cc, c = cc + 5 := ⟨c - 5, by omega⟩
    obtain ⟨r, D', hstep, hsum, hD'⟩ :=
      IH (b' + 1) (by omega) (by omega) cc (D0 + 3) (by omega)
    refine ⟨r, D', ?_, by omega, hD'⟩
    have hblk : ((0, b' + 5, cc + 5, D0, 0) : Q) [fm]⊢⁺ (0, b' + 1, cc, D0 + 3, 0) := by
      have := blockRound (b' + 1) cc D0
      rwa [show b' + 1 + 4 = b' + 5 from by ring] at this
    exact stepPlus_trans hblk hstep

/-- Tail loop, part 1 (`R2,R3,R1` super-rounds): with a positive counter and exponent,
    move register `c` into register `a`. -/
theorem tailT1 (D : ℕ) : ∀ c a, ((a, 0, c, D + 1, 1) : Q) [fm]⊢* (a + c, 0, 0, D + 1, 1) := by
  intro c
  induction c with
  | zero => intro a; rw [show a + 0 = a from by ring]; finish
  | succ c ih =>
    intro a
    have hr : ((a, 0, c + 1, D + 1, 1) : Q) [fm]⊢⁺ (a + 1, 0, c, D + 1, 1) := by execute fm 3
    apply stepStar_trans (stepPlus_stepStar hr)
    have := ih (a + 1)
    rw [show a + 1 + c = a + (c + 1) from by ring] at this
    exact this

/-- Tail loop, part 2 (`R2,R3` super-rounds): run register `d` down, growing registers
    `a` and `b`. -/
theorem tailT2 : ∀ D a B, ((a, B, 0, D, 1) : Q) [fm]⊢* (a + 2 * D, B + D, 0, 0, 1) := by
  intro D
  induction D with
  | zero => intro a B; rw [show a + 2 * 0 = a from by ring, show B + 0 = B from by ring]; finish
  | succ D ih =>
    intro a B
    have hr : ((a, B, 0, D + 1, 1) : Q) [fm]⊢⁺ (a + 2, B + 1, 0, D, 1) := by execute fm 2
    apply stepStar_trans (stepPlus_stepStar hr)
    have := ih (a + 2) (B + 1)
    rw [show a + 2 + 2 * D = a + 2 * (D + 1) from by ring,
      show B + 1 + D = B + (D + 1) from by ring] at this
    exact this

/-- Tail loop, part 3 (`R3` super-rounds): drain register `a` into registers `b`
    and `e`, reaching the next canonical state. -/
theorem tailT3 : ∀ a B e, ((a, B, 0, 0, e) : Q) [fm]⊢* (0, B + a, 0, 0, e + a) := by
  intro a
  induction a with
  | zero => intro B e; rw [show B + 0 = B from by ring, show e + 0 = e from by ring]; finish
  | succ a ih =>
    intro B e
    have hr : ((a + 1, B, 0, 0, e) : Q) [fm]⊢⁺ (a, B + 1, 0, 0, e + 1) := by execute fm 1
    apply stepStar_trans (stepPlus_stepStar hr)
    have := ih (B + 1) (e + 1)
    rw [show B + 1 + a = B + (a + 1) from by ring,
      show e + 1 + a = e + (a + 1) from by ring] at this
    exact this

/-- The canonical → next-canonical macro. From a canonical state `(0, b, 0, 0, e)` in
    the reachable regime (`b` odd, `5b + 9 ≤ 8e`), the machine reaches the next
    canonical state `(0, b + 2e, 0, 0, e')` with `b + 2e` odd, the counter `e' ≥ 1`,
    and the regime invariant preserved. -/
theorem cycle (b e : ℕ) (hodd : b % 2 = 1) (hpc : 5 * b + 9 ≤ 8 * e) :
    ∃ e', ((0, b, 0, 0, e) : Q) [fm]⊢⁺ (0, b + 2 * e, 0, 0, e') ∧
      (b + 2 * e) % 2 = 1 ∧ 5 * (b + 2 * e) + 9 ≤ 8 * e' := by
  have hA : ((0, b, 0, 0, e) : Q) [fm]⊢* (0, b, 2 * e, 0, 0) := by
    have := phaseA b e 0
    rwa [show (0 : ℕ) + 2 * e = 2 * e from by ring] at this
  obtain ⟨r, D', hdr, hsum, hD'⟩ := drainGen b hodd (2 * e) 0 (by omega)
  obtain ⟨D, rfl⟩ : ∃ D, D' = D + 1 := ⟨D' - 1, by omega⟩
  have hT1 : ((0, 0, r, D + 1, 1) : Q) [fm]⊢* (r, 0, 0, D + 1, 1) := by
    have := tailT1 D r 0; rwa [show 0 + r = r from by ring] at this
  have hT2 : ((r, 0, 0, D + 1, 1) : Q) [fm]⊢* (r + 2 * (D + 1), D + 1, 0, 0, 1) := by
    have := tailT2 (D + 1) r 0; rwa [show 0 + (D + 1) = D + 1 from by ring] at this
  have hT3 := tailT3 (r + 2 * (D + 1)) (D + 1) 1
  refine ⟨1 + (r + 2 * (D + 1)), ?_, by omega, by omega⟩
  have hchain : ((0, b, 0, 0, e) : Q) [fm]⊢⁺
      (0, (D + 1) + (r + 2 * (D + 1)), 0, 0, 1 + (r + 2 * (D + 1))) :=
    stepStar_stepPlus_stepPlus hA
      (stepPlus_stepStar_stepPlus hdr (stepStar_trans hT1 (stepStar_trans hT2 hT3)))
  rwa [show (D + 1) + (r + 2 * (D + 1)) = b + 2 * e from by omega] at hchain

/-- Opening: `c₀` reaches the first canonical state `(0, 3, 0, 0, 3)`. -/
theorem bootstrap : c₀ [fm]⊢* ((0, 3, 0, 0, 3) : Q) := by
  execute fm 8

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 3, 0, 0, 3) : Q)) bootstrap
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ b e, q = ((0, b, 0, 0, e) : Q) ∧ b % 2 = 1 ∧ 5 * b + 9 ≤ 8 * e)
  · rintro c ⟨b, e, rfl, hodd, hpc⟩
    obtain ⟨e', hstep, hodd', hpc'⟩ := cycle b e hodd hpc
    exact ⟨_, ⟨b + 2 * e, e', rfl, hodd', hpc'⟩, hstep⟩
  · exact ⟨3, 3, rfl, by decide, by omega⟩

end Sz23_694_unofficial_539
