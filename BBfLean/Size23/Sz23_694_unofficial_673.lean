import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #673: [9/35, 5/6, 49/33, 22/7, 231/2]

Vector representation:
```
 0  2 -1 -1  0
-1 -1  1  0  0
 0 -1  0  2 -1
 1  0  0 -1  1
-1  1  0  1  1
```

This Fractran program doesn't halt.

It is the register relabel `σ` (swap of registers `a` and `d`) of the proven cluster
member #628: `fm₆₇₃ ∘ σ = σ ∘ fm₆₂₈` as total functions. Consequently every phase lemma
of #628 ports verbatim under `σ`, but the reachable orbit lives on a *carry-shifted* copy
of #628's canonical family: here the canonical states are `(0, 0, 0, 2m+3, m)` (i.e. a
growing register `D = 2m+3` paired with a carry `e = m = (D-3)/2`), starting at
`(0, 0, 0, 3, 0)` after a two-step bootstrap from `c₀`. From such a state the machine first
empties `D` into `a` and `e` via `R4`, runs a mod-4 halving phase (`R5,R2,R1,R2,R2`
rounds, each with an extra `R5`-driven `e`-increment), then drains `c` and `e` back into
`D` via interleaved `R1,R3,R1` / `R3,R1,R1` super-rounds and an `R3` tail. The induced size
map on `D` is the same `3/2`-odometer as #628/#627: if `D ≡ 3 (mod 4)` then
`D ↦ (3D+1)/2`, and if `D ≡ 1 (mod 4)` then `D ↦ (3D+3)/2`; equivalently `m = 2j ↦ 3j+1`
and `m = 2j+1 ↦ 3j+3`. Both branches keep `D` odd and strictly increasing and always land
back on a canonical state, so the machine runs forever.

Author: Claude
Tokens used: 89845
-/

namespace Sz23_694_unofficial_673

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e+1⟩
  | _ => none

/-! ## Robust single-step lemmas (symbolic registers may appear). -/

/-- `R1` (highest priority): `c≥1 ∧ d≥1`. -/
theorem r1gen (d b c a e : ℕ) : ((a, b, c+1, d+1, e) : Q) [fm]⊢ (a, b+2, c, d, e) := by
  rfl

/-- `R2` when `c = 0` (so `R1` cannot fire), any `d`. -/
theorem r2gen_c0 (d b a e : ℕ) : ((a+1, b+1, 0, d, e) : Q) [fm]⊢ (a, b, 1, d, e) := by
  rcases d with _ | d <;> rfl

/-- `R2` when `d = 0` (so `R1` cannot fire), any `c`. -/
theorem r2gen_a0 (b c a e : ℕ) : ((a+1, b+1, c, 0, e) : Q) [fm]⊢ (a, b, c+1, 0, e) := by
  rcases c with _ | c <;> rfl

/-- `R3` when `d = 0` (so `R1` cannot fire) and `a = 0` (so `R2` cannot fire). -/
theorem r3gen_a0 (b c e : ℕ) : ((0, b+1, c, 0, e+1) : Q) [fm]⊢ (0, b, c, 2, e) := by
  rcases c with _ | c <;> rfl

/-- `R3` when `c = 0` and `a = 0` (so `R1`, `R2` cannot fire), any `d`. -/
theorem r3gen_c0 (d b e : ℕ) : ((0, b+1, 0, d, e+1) : Q) [fm]⊢ (0, b, 0, d+2, e) := by
  rcases d with _ | d <;> rfl

/-- `R4`: `d≥1`, all of `b, c` zero. -/
theorem r4gen (d a e : ℕ) : ((a, 0, 0, d+1, e) : Q) [fm]⊢ (a+1, 0, 0, d, e+1) := by
  rcases a with _ | a <;> rcases e with _ | e <;> rfl

/-- `R5` (this machine also increments `e`): all of `d, b` zero, `a≥1`. -/
theorem r5gen (c a e : ℕ) : ((a+1, 0, c, 0, e) : Q) [fm]⊢ (a, 1, c, 1, e+1) := by
  rcases c with _ | c <;> rfl

/-! ## Phase lemmas. -/

/-- Empty register `d` into `a` and `e` via repeated `R4`. -/
theorem phaseA : ∀ d a e, ((a, 0, 0, d, e) : Q) [fm]⊢* (a + d, 0, 0, 0, e + d) := by
  intro d; induction' d with d ih <;> intro a e
  · finish
  · apply stepStar_trans (step_stepStar (r4gen d a e))
    rw [show a + (d+1) = (a+1) + d from by ring, show e + (d+1) = (e+1) + d from by ring]
    exact ih (a+1) (e+1)

/-- One halving round: consumes 4 from `a`, adds 2 to `c`, adds 1 to `e` (the single `R5`). -/
theorem roundMid (c a e : ℕ) : ((a+4, 0, c, 0, e) : Q) [fm]⊢* (a, 0, c+2, 0, e+1) := by
  rcases c with _ | c
  · apply stepStar_trans (step_stepStar (r5gen 0 (a+3) e))
    apply stepStar_trans (step_stepStar (r2gen_c0 1 0 (a+2) (e+1)))
    apply stepStar_trans (step_stepStar (r1gen 0 0 0 (a+2) (e+1)))
    apply stepStar_trans (step_stepStar (r2gen_a0 1 0 (a+1) (e+1)))
    exact step_stepStar (r2gen_a0 0 1 a (e+1))
  · apply stepStar_trans (step_stepStar (r5gen (c+1) (a+3) e))
    apply stepStar_trans (step_stepStar (r1gen 0 1 c (a+3) (e+1)))
    apply stepStar_trans (step_stepStar (r2gen_a0 2 c (a+2) (e+1)))
    apply stepStar_trans (step_stepStar (r2gen_a0 1 (c+1) (a+1) (e+1)))
    exact step_stepStar (r2gen_a0 0 (c+2) a (e+1))

/-- Iterated halving rounds: `k` rounds add `k` to `e`. -/
theorem phase2iter : ∀ k c r e, ((4*k+r, 0, c, 0, e) : Q) [fm]⊢* (r, 0, c+2*k, 0, e+k) := by
  intro k; induction' k with k ih <;> intro c r e
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 4*(k+1)+r = (4*k+r)+4 from by ring]
    apply stepStar_trans (roundMid c (4*k+r) e)
    rw [show c+2*(k+1) = (c+2)+2*k from by ring, show e+(k+1) = (e+1)+k from by ring]
    exact ih (c+2) r (e+1)

/-- Residue `r = 1`: leftover `a = 1` finishes with a single `R5`. -/
theorem finish1 (c e : ℕ) : ((1, 0, c, 0, e) : Q) [fm]⊢* (0, 1, c, 1, e+1) := by
  exact step_stepStar (r5gen c 0 e)

/-- Residue `r = 3`: leftover `a = 3` finishes to `(0,1,c+1,0,e+1)`. -/
theorem finish3 (c e : ℕ) : ((3, 0, c, 0, e) : Q) [fm]⊢* (0, 1, c+1, 0, e+1) := by
  rcases c with _ | c
  · apply stepStar_trans (step_stepStar (r5gen 0 2 e))
    apply stepStar_trans (step_stepStar (r2gen_c0 1 0 1 (e+1)))
    apply stepStar_trans (step_stepStar (r1gen 0 0 0 1 (e+1)))
    exact step_stepStar (r2gen_a0 1 0 0 (e+1))
  · apply stepStar_trans (step_stepStar (r5gen (c+1) 2 e))
    apply stepStar_trans (step_stepStar (r1gen 0 1 c 2 (e+1)))
    apply stepStar_trans (step_stepStar (r2gen_a0 2 c 1 (e+1)))
    exact step_stepStar (r2gen_a0 1 (c+1) 0 (e+1))

/-- Drain super-round for the `d = 1` branch: `R1,R3,R1` keeps `d = 1`, consumes `2c,1e`. -/
theorem drainC1 : ∀ j b c e, ((0, b, 2*j+c, 1, e+j) : Q) [fm]⊢* (0, b+3*j, c, 1, e) := by
  intro j; induction' j with j ih <;> intro b c e
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(j+1)+c = (2*j+c)+2 from by ring, show e+(j+1) = (e+j)+1 from by ring]
    apply stepStar_trans (step_stepStar (r1gen 0 b ((2*j+c)+1) 0 ((e+j)+1)))
    apply stepStar_trans (step_stepStar (r3gen_a0 (b+1) ((2*j+c)+1) (e+j)))
    apply stepStar_trans (step_stepStar (r1gen 1 (b+1) (2*j+c) 0 (e+j)))
    rw [show b+3*(j+1) = (b+3)+3*j from by ring]
    exact ih (b+3) c e

/-- Drain super-round for the `d = 0` branch: `R3,R1,R1` returns to `d = 0`, consumes `2c,1e`. -/
theorem drainC : ∀ j b c e, ((0, b+1, 2*j+c, 0, e+j) : Q) [fm]⊢* (0, b+1+3*j, c, 0, e) := by
  intro j; induction' j with j ih <;> intro b c e
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(j+1)+c = (2*j+c)+2 from by ring, show e+(j+1) = (e+j)+1 from by ring]
    apply stepStar_trans (step_stepStar (r3gen_a0 b ((2*j+c)+2) (e+j)))
    apply stepStar_trans (step_stepStar (r1gen 1 b ((2*j+c)+1) 0 (e+j)))
    apply stepStar_trans (step_stepStar (r1gen 0 (b+2) (2*j+c) 0 (e+j)))
    rw [show b+1+3*(j+1) = (b+3)+1+3*j from by ring]
    exact ih (b+3) c e

/-- Final `R3` tail (`c = 0`): drains `b` into `d`, consuming `b` from `e`, leaving carry `f`. -/
theorem drainB : ∀ b d f, ((0, b, 0, d, b+f) : Q) [fm]⊢* (0, 0, 0, d+2*b, f) := by
  intro b; induction' b with b ih <;> intro d f
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · rw [show b+1+f = (b+f)+1 from by ring]
    apply stepStar_trans (step_stepStar (r3gen_c0 d b (b+f)))
    rw [show d+2*(b+1) = (d+2)+2*b from by ring]
    exact ih (d+2) f

/-! ## Canonical → canonical macros (canonical state `(0, 0, 0, 2m+3, m)`). -/

/-- `m = 2j` (so `D = 4j+3 ≡ 3 (mod 4)`): `D ↦ 6j+5`, carry `2j ↦ 3j+1`. -/
theorem macroEven : ∀ j, ((0, 0, 0, 4*j+3, 2*j) : Q) [fm]⊢⁺ (0, 0, 0, 6*j+5, 3*j+1) := by
  intro j
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*j+3) 0 (2*j))
  simp only [Nat.zero_add]
  rw [show 2*j+(4*j+3) = 6*j+3 from by ring]
  apply stepStar_trans (phase2iter j 0 3 (6*j+3))
  simp only [Nat.zero_add]
  rw [show 6*j+3+j = 7*j+3 from by ring]
  apply stepStar_trans (finish3 (2*j) (7*j+3))
  rw [show (7*j+3+1 : ℕ) = (6*j+4)+j from by ring]
  apply stepStar_trans (drainC j 0 1 (6*j+4))
  rw [show (0+1+3*j : ℕ) = 3*j+1 from by ring]
  apply stepStar_trans (step_stepStar (r3gen_a0 (3*j) 1 (6*j+3)))
  apply stepStar_trans (step_stepStar (r1gen 1 (3*j) 0 0 (6*j+3)))
  rw [show (6*j+3 : ℕ) = (3*j+2)+(3*j+1) from by ring,
    show (6*j+5 : ℕ) = 1+2*(3*j+2) from by ring]
  exact drainB (3*j+2) 1 (3*j+1)

/-- `m = 2j+1` (so `D = 4j+5 ≡ 1 (mod 4)`): `D ↦ 6j+9`, carry `2j+1 ↦ 3j+3`. -/
theorem macroOdd : ∀ j, ((0, 0, 0, 4*j+5, 2*j+1) : Q) [fm]⊢⁺ (0, 0, 0, 6*j+9, 3*j+3) := by
  intro j
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*j+5) 0 (2*j+1))
  simp only [Nat.zero_add]
  rw [show 2*j+1+(4*j+5) = 6*j+6 from by ring]
  rw [show (4*j+5 : ℕ) = 4*(j+1)+1 from by ring]
  apply stepStar_trans (phase2iter (j+1) 0 1 (6*j+6))
  simp only [Nat.zero_add]
  rw [show 2*(j+1) = 2*j+2 from by ring, show 6*j+6+(j+1) = 7*j+7 from by ring]
  apply stepStar_trans (finish1 (2*j+2) (7*j+7))
  rw [show (7*j+7+1 : ℕ) = (6*j+7)+(j+1) from by ring,
    show (2*j+2 : ℕ) = 2*(j+1)+0 from by ring]
  apply stepStar_trans (drainC1 (j+1) 1 0 (6*j+7))
  rw [show (1+3*(j+1) : ℕ) = 3*j+4 from by ring,
    show (6*j+7 : ℕ) = (3*j+4)+(3*j+3) from by ring,
    show (6*j+9 : ℕ) = 1+2*(3*j+4) from by ring]
  exact drainB (3*j+4) 1 (3*j+3)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 0, 3, 0) : Q)) (by execute fm 2)
  apply progress_nonhalt (P := fun q ↦ ∃ m, q = ((0, 0, 0, 2*m+3, m) : Q))
  · rintro q ⟨m, rfl⟩
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨(0, 0, 0, 6*j+5, 3*j+1), ⟨3*j+1, ?_⟩, ?_⟩
      · rw [show 2*(3*j+1)+3 = 6*j+5 from by ring]
      · rw [show 2*(2*j)+3 = 4*j+3 from by ring]; exact macroEven j
    · refine ⟨(0, 0, 0, 6*j+9, 3*j+3), ⟨3*j+3, ?_⟩, ?_⟩
      · rw [show 2*(3*j+3)+3 = 6*j+9 from by ring]
      · rw [show 2*(2*j+1)+3 = 4*j+5 from by ring]; exact macroOdd j
  · exact ⟨0, rfl⟩

end Sz23_694_unofficial_673
