import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #629: [9/10, 5/21, 4/33, 847/2, 6/7]

Vector representation:
```
-1  2 -1  0  0
 0 -1  1 -1  0
 2 -1  0  0 -1
-1  0  0  1  2
 1  1  0 -1  0
```

This Fractran program doesn't halt.

The orbit visits a canonical family `(2m+1, 0, 0, 0, e)` of an always-odd size register
`A = 2m+1` paired with a *free* carry register `e` that simply accumulates. From such a state
the machine first empties `A` into `d` and `e` via `R4` (each firing adds 1 to `d` and — unlike
sibling #628 — adds 2 to `e`), then runs a mod-4 "halving" phase (`R5,R2,R1,R2,R2` rounds, each
consuming 4 from `d` and adding 2 to `c`, with `R5` leaving `e` untouched here), and finally drains
`c` and `e` back into `A` via interleaved `R1,R3,R1` / `R3,R1,R1` super-rounds followed by an `R3`
tail. The net effect on the carry is exactly `e ↦ e + A`, so `e` is a genuinely independent growing
coordinate rather than the slaved `(A-1)/2` of #628. The induced size map is identical to cluster
member #628: if `A ≡ 1 (mod 4)` then `A ↦ (3A+3)/2`, and if `A ≡ 3 (mod 4)` then `A ↦ (3A+1)/2`.
Both branches keep `A` odd and strictly increasing and always land back on a canonical state, so
the machine runs forever.

Author: Claude
Tokens used: 65669
-/

namespace Sz23_694_unofficial_629

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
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

/-- `R4` (this machine adds 2 to `e`): `a≥1`, all of `b, c` zero. -/
theorem r4gen (a d e : ℕ) : ((a+1, 0, 0, d, e) : Q) [fm]⊢ (a, 0, 0, d+1, e+2) := by
  rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- `R5` (this machine leaves `e` unchanged): all of `a, b` zero, `d≥1`. -/
theorem r5gen (c d e : ℕ) : ((0, 0, c, d+1, e) : Q) [fm]⊢ (1, 1, c, d, e) := by
  rfl

/-! ## Phase lemmas. -/

/-- Empty register `a` into `d` (adds `a`) and `e` (adds `2a`) via repeated `R4`. -/
theorem phaseA : ∀ a d e, ((a, 0, 0, d, e) : Q) [fm]⊢* (0, 0, 0, d + a, e + 2*a) := by
  intro a; induction' a with a ih <;> intro d e
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · apply stepStar_trans (step_stepStar (r4gen a d e))
    rw [show d + (a+1) = (d+1) + a from by ring, show e + 2*(a+1) = (e+2) + 2*a from by ring]
    exact ih (d+1) (e+2)

/-- One halving round: consumes 4 from `d`, adds 2 to `c`, leaves `e` unchanged. -/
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

/-- Iterated halving rounds: `k` rounds add `2k` to `c`, leave `e` unchanged. -/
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

/-- Final `R3` tail (`c = 0`): drains `b` into `a`, consuming `b` from `e`, leaving carry `f`. -/
theorem drainB : ∀ b a f, ((a, b, 0, 0, b+f) : Q) [fm]⊢* (a+2*b, 0, 0, 0, f) := by
  intro b; induction' b with b ih <;> intro a f
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · rw [show b+1+f = (b+f)+1 from by ring]
    apply stepStar_trans (step_stepStar (r3gen_c0 a b (b+f)))
    rw [show a+2*(b+1) = (a+2)+2*b from by ring]
    exact ih (a+2) f

/-! ## Canonical → canonical macros (canonical state `(2m+1, 0, 0, 0, e)`, free carry `e`). -/

/-- `m = 2k` (so `A = 4k+1`): `A ↦ 6k+3`, carry `e ↦ e+4k+1 = e+A`. -/
theorem macroEven : ∀ k e, ((4*k+1, 0, 0, 0, e) : Q) [fm]⊢⁺ (6*k+3, 0, 0, 0, e+4*k+1) := by
  intro k e
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+1) 0 e)
  simp only [Nat.zero_add]
  rw [show e+2*(4*k+1) = e+8*k+2 from by ring]
  apply stepStar_trans (phase2iter k 0 1 (e+8*k+2))
  simp only [Nat.zero_add]
  apply stepStar_trans (finish1 (2*k) (e+8*k+2))
  rw [show e+8*k+2 = (e+7*k+2)+k from by ring]
  apply stepStar_trans (drainC1 k 1 0 (e+7*k+2))
  rw [show e+7*k+2 = (1+3*k)+(e+4*k+1) from by ring,
    show (6*k+3 : ℕ) = 1+2*(1+3*k) from by ring]
  exact drainB (1+3*k) 1 (e+4*k+1)

/-- `m = 2k+1` (so `A = 4k+3`): `A ↦ 6k+5`, carry `e ↦ e+4k+3 = e+A`. -/
theorem macroOdd : ∀ k e, ((4*k+3, 0, 0, 0, e) : Q) [fm]⊢⁺ (6*k+5, 0, 0, 0, e+4*k+3) := by
  intro k e
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+3) 0 e)
  simp only [Nat.zero_add]
  rw [show e+2*(4*k+3) = e+8*k+6 from by ring]
  apply stepStar_trans (phase2iter k 0 3 (e+8*k+6))
  simp only [Nat.zero_add]
  apply stepStar_trans (finish3 (2*k) (e+8*k+6))
  rw [show e+8*k+6 = (e+7*k+6)+k from by ring]
  apply stepStar_trans (drainC k 0 1 (e+7*k+6))
  rw [show (0+1+3*k : ℕ) = 3*k+1 from by ring]
  apply stepStar_trans (step_stepStar (r3gen_a0 (3*k) 1 (e+7*k+5)))
  apply stepStar_trans (step_stepStar (r1gen 1 (3*k) 0 0 (e+7*k+5)))
  rw [show e+7*k+5 = (3*k+2)+(e+4*k+3) from by ring,
    show (6*k+5 : ℕ) = 1+2*(3*k+2) from by ring]
  exact drainB (3*k+2) 1 (e+4*k+3)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (P := fun q ↦ ∃ m e, q = ((2*m+1, 0, 0, 0, e) : Q))
  · rintro q ⟨m, e, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨(6*k+3, 0, 0, 0, e+4*k+1), ⟨3*k+1, e+4*k+1, ?_⟩, ?_⟩
      · rw [show 2*(3*k+1)+1 = 6*k+3 from by ring]
      · rw [show 2*(2*k)+1 = 4*k+1 from by ring]; exact macroEven k e
    · refine ⟨(6*k+5, 0, 0, 0, e+4*k+3), ⟨3*k+2, e+4*k+3, ?_⟩, ?_⟩
      · rw [show 2*(3*k+2)+1 = 6*k+5 from by ring]
      · rw [show 2*(2*k+1)+1 = 4*k+3 from by ring]; exact macroOdd k e
  · exact ⟨0, 0, rfl⟩

end Sz23_694_unofficial_629
