import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #627: [9/10, 5/21, 4/33, 77/2, 6/7]

Vector representation:
```
-1  2 -1  0  0
 0 -1  1 -1  0
 2 -1  0  0 -1
-1  0  0  1  1
 1  1  0 -1  0
```

This Fractran program doesn't halt.

The orbit visits a canonical family `(A, 0, 0, 0, 0)` indexed by an always-odd size
register `A` (start `A = 1`). From such a state the machine first empties `A` into `d`
and `e` via `R4` (giving `(0,0,0,A,A)`), then runs a mod-4 "halving" phase
(`R5,R1,R2,R2,R2` rounds, each consuming 4 from `d` and adding 2 to `c`) that turns
`d ≈ A` into `c ≈ A/2` while leaving `e ≈ A` alone, and finally drains `c` and `e`
back into `A` via interleaved `R1,R3,R1` (resp. `R3,R1,R1`) super-rounds that keep the
invariant `e = b + 2c`, followed by an `R3` tail once `c = 0`. This computes the same
canonical map as cluster member #495 despite a different internal path (here the middle
fractions are permuted, flipping the priority of `R1` over `R2`, so the machine is *not*
a total-function relabel of #495): if `A ≡ 1 (mod 4)` then `A ↦ (3A+3)/2`, and if
`A ≡ 3 (mod 4)` then `A ↦ (3A+1)/2`. Both branches keep `A` odd and strictly increasing
and always land back on a canonical state, so the machine runs forever.

Author: Claude
Tokens used: 116887
-/

namespace Sz23_694_unofficial_627

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-! ## Robust single-step lemmas (symbolic registers may appear). -/

/-- `R1` (highest priority): `a≥1 ∧ c≥1`. -/
theorem r1gen (a b c d e : ℕ) : ((a+1, b, c+1, d, e) : Q) [fm]⊢ (a, b+2, c, d, e) := by
  rfl

/-- `R2` when `c = 0` (so `R1` cannot fire), any `a`. -/
theorem r2gen_c0 (a b d e : ℕ) : ((a, b+1, 0, d+1, e) : Q) [fm]⊢ (a, b, 1, d, e) := by
  rcases a with _ | a <;> rfl

/-- `R2` when `a = 0` (so `R1` cannot fire), any `c`. -/
theorem r2gen_a0 (b c d e : ℕ) : ((0, b+1, c, d+1, e) : Q) [fm]⊢ (0, b, c+1, d, e) := by
  rfl

/-- `R3` when `a = 0` (so `R1` cannot fire) and `d = 0` (so `R2` cannot fire). -/
theorem r3gen_a0 (b c e : ℕ) : ((0, b+1, c, 0, e+1) : Q) [fm]⊢ (2, b, c, 0, e) := by
  rfl

/-- `R3` when `c = 0` and `d = 0` (so `R1`, `R2` cannot fire), any `a`. -/
theorem r3gen_c0 (a b e : ℕ) : ((a, b+1, 0, 0, e+1) : Q) [fm]⊢ (a+2, b, 0, 0, e) := by
  rcases a with _ | a <;> rfl

/-- `R4`: `a≥1`, all of `b, c` zero. -/
theorem r4gen (a d e : ℕ) : ((a+1, 0, 0, d, e) : Q) [fm]⊢ (a, 0, 0, d+1, e+1) := by
  rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- `R5`: all of `a, b` zero, `d≥1`. -/
theorem r5gen (c d e : ℕ) : ((0, 0, c, d+1, e) : Q) [fm]⊢ (1, 1, c, d, e) := by
  rfl

/-! ## Phase lemmas. -/

/-- Empty register `a` into `d` and `e` via repeated `R4`. -/
theorem phaseA : ∀ a d e, ((a, 0, 0, d, e) : Q) [fm]⊢* (0, 0, 0, d + a, e + a) := by
  intro a; induction' a with a ih <;> intro d e
  · finish
  · apply stepStar_trans (step_stepStar (r4gen a d e))
    rw [show d + (a+1) = (d+1) + a from by ring, show e + (a+1) = (e+1) + a from by ring]
    exact ih (d+1) (e+1)

/-- One halving round: consumes 4 from `d`, adds 2 to `c` (two step sequences by parity of `c`). -/
theorem roundMid (c d e : ℕ) : ((0, 0, c, d+4, e) : Q) [fm]⊢* (0, 0, c+2, d, e) := by
  rcases c with _ | c
  · apply stepStar_trans (step_stepStar (r5gen 0 (d+3) e))
    apply stepStar_trans (step_stepStar (r2gen_c0 1 0 (d+2) e))
    apply stepStar_trans (step_stepStar (r1gen 0 0 0 (d+2) e))
    apply stepStar_trans (step_stepStar (r2gen_a0 1 0 (d+1) e))
    exact step_stepStar (r2gen_a0 0 1 d e)
  · apply stepStar_trans (step_stepStar (r5gen (c+1) (d+3) e))
    apply stepStar_trans (step_stepStar (r1gen 0 1 c (d+3) e))
    apply stepStar_trans (step_stepStar (r2gen_a0 2 c (d+2) e))
    apply stepStar_trans (step_stepStar (r2gen_a0 1 (c+1) (d+1) e))
    exact step_stepStar (r2gen_a0 0 (c+2) d e)

/-- Iterated halving rounds. -/
theorem phase2iter : ∀ k c r e, ((0, 0, c, 4*k+r, e) : Q) [fm]⊢* (0, 0, c+2*k, r, e) := by
  intro k; induction' k with k ih <;> intro c r e
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 4*(k+1)+r = (4*k+r)+4 from by ring]
    apply stepStar_trans (roundMid c (4*k+r) e)
    rw [show c+2*(k+1) = (c+2)+2*k from by ring]
    exact ih (c+2) r e

/-- Residue `r = 1`: leftover `d = 1` finishes with a single `R5`. -/
theorem finish1 (c e : ℕ) : ((0, 0, c, 1, e) : Q) [fm]⊢* (1, 1, c, 0, e) := by
  exact step_stepStar (r5gen c 0 e)

/-- Residue `r = 3`: leftover `d = 3` finishes to `(0,1,c+1,0,e)`. -/
theorem finish3 (c e : ℕ) : ((0, 0, c, 3, e) : Q) [fm]⊢* (0, 1, c+1, 0, e) := by
  rcases c with _ | c
  · apply stepStar_trans (step_stepStar (r5gen 0 2 e))
    apply stepStar_trans (step_stepStar (r2gen_c0 1 0 1 e))
    apply stepStar_trans (step_stepStar (r1gen 0 0 0 1 e))
    exact step_stepStar (r2gen_a0 1 0 0 e)
  · apply stepStar_trans (step_stepStar (r5gen (c+1) 2 e))
    apply stepStar_trans (step_stepStar (r1gen 0 1 c 2 e))
    apply stepStar_trans (step_stepStar (r2gen_a0 2 c 1 e))
    exact step_stepStar (r2gen_a0 1 (c+1) 0 e)

/-- Drain super-round for the `a = 1` branch: `R1,R3,R1` keeps `a = 1`, consumes `2c,1e`. -/
theorem drainC1 : ∀ j b c e, ((1, b, 2*j+c, 0, e+j) : Q) [fm]⊢* (1, b+3*j, c, 0, e) := by
  intro j; induction' j with j ih <;> intro b c e
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(j+1)+c = (2*j+c)+2 from by ring, show e+(j+1) = (e+j)+1 from by ring]
    apply stepStar_trans (step_stepStar (r1gen 0 b ((2*j+c)+1) 0 ((e+j)+1)))
    apply stepStar_trans (step_stepStar (r3gen_a0 (b+1) ((2*j+c)+1) (e+j)))
    apply stepStar_trans (step_stepStar (r1gen 1 (b+1) (2*j+c) 0 (e+j)))
    rw [show b+3*(j+1) = (b+3)+3*j from by ring]
    exact ih (b+3) c e

/-- Drain super-round for the `a = 0` branch: `R3,R1,R1` returns to `a = 0`, consumes `2c,1e`. -/
theorem drainC : ∀ j b c e, ((0, b+1, 2*j+c, 0, e+j) : Q) [fm]⊢* (0, b+1+3*j, c, 0, e) := by
  intro j; induction' j with j ih <;> intro b c e
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(j+1)+c = (2*j+c)+2 from by ring, show e+(j+1) = (e+j)+1 from by ring]
    apply stepStar_trans (step_stepStar (r3gen_a0 b ((2*j+c)+2) (e+j)))
    apply stepStar_trans (step_stepStar (r1gen 1 b ((2*j+c)+1) 0 (e+j)))
    apply stepStar_trans (step_stepStar (r1gen 0 (b+2) (2*j+c) 0 (e+j)))
    rw [show b+1+3*(j+1) = (b+3)+1+3*j from by ring]
    exact ih (b+3) c e

/-- Final `R3` tail (`c = 0`, invariant `e = b`): `(a, b, 0, 0, b) ⊢* (a+2b, 0, 0, 0, 0)`. -/
theorem drainB : ∀ b a, ((a, b, 0, 0, b) : Q) [fm]⊢* (a+2*b, 0, 0, 0, 0) := by
  intro b; induction' b with b ih <;> intro a
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · apply stepStar_trans (step_stepStar (r3gen_c0 a b b))
    rw [show a+2*(b+1) = (a+2)+2*b from by ring]
    exact ih (a+2)

/-! ## Canonical → canonical macros. -/

/-- `A = 4k+1`: `A ↦ 6k+3`. -/
theorem macroEven : ∀ k, ((4*k+1, 0, 0, 0, 0) : Q) [fm]⊢⁺ (6*k+3, 0, 0, 0, 0) := by
  intro k
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+1) 0 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (phase2iter k 0 1 (4*k+1))
  simp only [Nat.zero_add]
  apply stepStar_trans (finish1 (2*k) (4*k+1))
  rw [show (4*k+1 : ℕ) = (3*k+1)+k from by ring]
  apply stepStar_trans (drainC1 k 1 0 (3*k+1))
  rw [show (1+3*k : ℕ) = 3*k+1 from by ring, show (6*k+3 : ℕ) = 1+2*(3*k+1) from by ring]
  exact drainB (3*k+1) 1

/-- `A = 4k+3`: `A ↦ 6k+5`. -/
theorem macroOdd : ∀ k, ((4*k+3, 0, 0, 0, 0) : Q) [fm]⊢⁺ (6*k+5, 0, 0, 0, 0) := by
  intro k
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+3) 0 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (phase2iter k 0 3 (4*k+3))
  simp only [Nat.zero_add]
  apply stepStar_trans (finish3 (2*k) (4*k+3))
  rw [show (4*k+3 : ℕ) = (3*k+3)+k from by ring]
  apply stepStar_trans (drainC k 0 1 (3*k+3))
  rw [show (0+1+3*k : ℕ) = 3*k+1 from by ring]
  apply stepStar_trans (step_stepStar (r3gen_a0 (3*k) 1 (3*k+2)))
  apply stepStar_trans (step_stepStar (r1gen 1 (3*k) 0 0 (3*k+2)))
  rw [show (6*k+5 : ℕ) = 1+2*(3*k+2) from by ring]
  exact drainB (3*k+2) 1

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (P := fun q ↦ ∃ m, q = ((2*m+1, 0, 0, 0, 0) : Q))
  · rintro q ⟨m, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨(6*k+3, 0, 0, 0, 0), ⟨3*k+1, ?_⟩, ?_⟩
      · rw [show 2*(3*k+1)+1 = 6*k+3 from by ring]
      · rw [show 2*(2*k)+1 = 4*k+1 from by ring]; exact macroEven k
    · refine ⟨(6*k+5, 0, 0, 0, 0), ⟨3*k+2, ?_⟩, ?_⟩
      · rw [show 2*(3*k+2)+1 = 6*k+5 from by ring]
      · rw [show 2*(2*k+1)+1 = 4*k+3 from by ring]; exact macroOdd k
  · exact ⟨0, rfl⟩

end Sz23_694_unofficial_627
