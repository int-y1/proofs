import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #478: [7/15, 18/77, 11/3, 25/121, 147/2]

Vector representation:
```
 0 -1 -1  1  0
 1  2  0 -1 -1
 0 -1  0  0  1
 0  0  2  0 -2
-1  1  0  2  0
```

This Fractran program doesn't halt.

The orbit settles into two alternating canonical families `X m = (1,0,0,2m+2,0)`
and `Y k = (3,0,0,2k+1,0)`, connected by two clean affine macro-transitions
`X m ⊢⁺ Y (3m+3)` and `Y k ⊢⁺ X (3k+5)`, i.e. the size register `D` (register `d`)
maps `D ↦ 3D+1` when `D` is even and `D ↦ 3D+9` when `D` is odd, with the parity of
`D` (and hence the `1`/`3` value of register `a`) preserved forever.  This machine is
a fraction-order variant of #473 (rules R2/R3 are swapped in priority), which yields
the identical index map but a different internal phase structure: each macro opens
with `R5`,`R3`, runs an `R2`,`R3` ladder that transfers `d` into `a`/`b` while `e`
counts up, drains `b` into `e` via `R3`, turns `e` into the transfer register `c` via
an `R4` drain (with a short 5-step `R5,R1,R2,R1,R1` transient when `e` finishes odd),
and finally empties `c` back into `d` (`3` per unit) via an `R5,R1` drain.  Since both
macros always land on the next canonical state (the size register grows like `3D`),
the machine never halts.  A `progress_nonhalt_simple` over the `Bool × ℕ` index family
closes it.

Author: Claude
Tokens used: 80519
-/

namespace Sz23_694_unofficial_478

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+2⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+2, e⟩
  | _ => none

/-! ## Single-step lemmas (discharged by `simp [fm]` to avoid match-reduction stalls) -/

/-- `R1`: `b,c` decrement into `d`. -/
theorem T1 (a b c d e : ℕ) : (⟨a, b+1, c+1, d, e⟩ : Q) [fm]⊢ ⟨a, b, c, d+1, e⟩ := by simp [fm]
/-- `R2` with `c = 0` (ladder round): `d,e` decrement into `a,b`. -/
theorem T2 (a b d e : ℕ) : (⟨a, b, 0, d+1, e+1⟩ : Q) [fm]⊢ ⟨a+1, b+2, 0, d, e⟩ := by simp [fm]
/-- `R3` with `e = 0` (opening / ladder): `b ↦ b-1`, `e ↦ 1`. -/
theorem T3e0 (a b d : ℕ) : (⟨a, b+1, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, b, 0, d, 1⟩ := by simp [fm]
/-- `R3` with `d = 0` (b-drain): `b ↦ b-1`, `e ↦ e+1`. -/
theorem T3d0 (a b e : ℕ) : (⟨a, b+1, 0, 0, e⟩ : Q) [fm]⊢ ⟨a, b, 0, 0, e+1⟩ := by simp [fm]
/-- `R4`: `e ↦ e-2`, `c ↦ c+2`. -/
theorem T4 (a c e : ℕ) : (⟨a, 0, c, 0, e+2⟩ : Q) [fm]⊢ ⟨a, 0, c+2, 0, e⟩ := by simp [fm]
/-- `R5` with `b = 0`, `e = 0` (canonical / c-drain): `a ↦ a-1`, `b ↦ 1`, `d ↦ d+2`. -/
theorem T5 (a c d : ℕ) : (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 1, c, d+2, 0⟩ := by simp [fm]

/-! ## Phase lemmas -/

/-- The `R2`,`R3` ladder: transfers `d` into `a` and `b` while `e` stays at `1`. -/
theorem ladder2 : ∀ D a b, (⟨a, b, 0, D, 1⟩ : Q) [fm]⊢* ⟨a+D, b+D, 0, 0, 1⟩ := by
  intro D
  induction' D with D ih <;> intro a b
  · finish
  · refine stepStar_trans (step_stepStar (T2 a b D 0)) ?_
    refine stepStar_trans (step_stepStar (T3e0 (a+1) (b+1) D)) ?_
    have h := ih (a+1) (b+1)
    rw [show a+(D+1) = (a+1)+D from by omega, show b+(D+1) = (b+1)+D from by omega]
    exact h

/-- `R3` drain of `b` into `e` (with `c = d = 0`). -/
theorem bDrain : ∀ b a e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e+b⟩ := by
  intro b
  induction' b with b ih <;> intro a e
  · finish
  · refine stepStar_trans (step_stepStar (T3d0 a b e)) ?_
    have h := ih a (e+1)
    rw [show e+(b+1) = (e+1)+b from by omega]
    exact h

/-- `R4` drain of an even `e` into `c`. -/
theorem r4even : ∀ t a c, (⟨a, 0, c, 0, 2*t⟩ : Q) [fm]⊢* ⟨a, 0, c+2*t, 0, 0⟩ := by
  intro t
  induction' t with t ih <;> intro a c
  · finish
  · refine stepStar_trans (step_stepStar (T4 a c (2*t))) ?_
    have h := ih a (c+2)
    rw [show c+2*(t+1) = (c+2)+2*t from by omega]
    exact h

/-- `R4` drain of an odd `e` into `c`, leaving `e = 1`. -/
theorem r4odd : ∀ t a c, (⟨a, 0, c, 0, 2*t+1⟩ : Q) [fm]⊢* ⟨a, 0, c+2*t, 0, 1⟩ := by
  intro t
  induction' t with t ih <;> intro a c
  · finish
  · refine stepStar_trans (step_stepStar (T4 a c (2*t+1))) ?_
    have h := ih a (c+2)
    rw [show c+2*(t+1) = (c+2)+2*t from by omega]
    exact h

/-- `R5`,`R1` drain: empties `c` into `d` (`3` per unit), reducing `a`. -/
theorem drainC : ∀ c a d, (⟨a+c, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+3*c, 0⟩ := by
  intro c
  induction' c with c ih <;> intro a d
  · finish
  · rw [show a+(c+1) = (a+c)+1 from by omega]
    refine stepStar_trans (step_stepStar (T5 (a+c) (c+1) d)) ?_
    refine stepStar_trans (step_stepStar (T1 (a+c) 0 c (d+2) 0)) ?_
    have h := ih a (d+3)
    rw [show d+3*(c+1) = (d+3)+3*c from by omega]
    exact h

/-- The 5-step transient entered when `e` finishes odd: `c ↦ c-3`, `d ↦ 4`, `e ↦ 0`. -/
theorem transient (a c : ℕ) : (⟨a+1, 0, c+3, 0, 1⟩ : Q) [fm]⊢* ⟨a+1, 0, c, 4, 0⟩ := by
  refine stepStar_trans (step_stepStar (show (⟨a+1,0,c+3,0,1⟩:Q) [fm]⊢ ⟨a,1,c+3,2,1⟩ from by simp [fm])) ?_
  refine stepStar_trans (step_stepStar (show (⟨a,1,c+3,2,1⟩:Q) [fm]⊢ ⟨a,0,c+2,3,1⟩ from by simp [fm])) ?_
  refine stepStar_trans (step_stepStar (show (⟨a,0,c+2,3,1⟩:Q) [fm]⊢ ⟨a+1,2,c+2,2,0⟩ from by simp [fm])) ?_
  refine stepStar_trans (step_stepStar (show (⟨a+1,2,c+2,2,0⟩:Q) [fm]⊢ ⟨a+1,1,c+1,3,0⟩ from by simp [fm])) ?_
  refine stepStar_trans (step_stepStar (show (⟨a+1,1,c+1,3,0⟩:Q) [fm]⊢ ⟨a+1,0,c,4,0⟩ from by simp [fm])) ?_
  finish

/-! ## Canonical family and macro-transitions -/

def Cf : Bool × ℕ → Q
  | (false, m) => ⟨1, 0, 0, 2*m+2, 0⟩
  | (true, k)  => ⟨3, 0, 0, 2*k+1, 0⟩

/-- `X m ⊢⁺ Y (3m+3)` (`D` even: `D ↦ 3D+1`). -/
theorem macroXY (m : ℕ) : (⟨1, 0, 0, 2*m+2, 0⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, 2*(3*m+3)+1, 0⟩ := by
  refine stepPlus_stepStar_stepPlus (step_stepPlus (T5 0 0 (2*m+2))) ?_
  rw [show (2*m+2)+2 = 2*m+4 from by omega]
  refine stepStar_trans (step_stepStar (T3e0 0 0 (2*m+4))) ?_
  refine stepStar_trans (ladder2 (2*m+4) 0 0) ?_
  rw [show 0+(2*m+4) = 2*m+4 from by omega]
  refine stepStar_trans (bDrain (2*m+4) (2*m+4) 1) ?_
  rw [show 1+(2*m+4) = 2*(m+2)+1 from by omega]
  refine stepStar_trans (r4odd (m+2) (2*m+4) 0) ?_
  rw [show 0+2*(m+2) = 2*m+4 from by omega]
  refine stepStar_trans (transient (2*m+3) (2*m+1)) ?_
  have h := drainC (2*m+1) 3 4
  rw [show 3+(2*m+1) = 2*m+4 from by omega] at h
  rw [show (2*(3*m+3)+1 : ℕ) = 4+3*(2*m+1) from by omega]
  exact h

/-- `Y k ⊢⁺ X (3k+5)` (`D` odd: `D ↦ 3D+9`). -/
theorem macroYX (k : ℕ) : (⟨3, 0, 0, 2*k+1, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 2*(3*k+5)+2, 0⟩ := by
  refine stepPlus_stepStar_stepPlus (step_stepPlus (T5 2 0 (2*k+1))) ?_
  rw [show (2*k+1)+2 = 2*k+3 from by omega]
  refine stepStar_trans (step_stepStar (T3e0 2 0 (2*k+3))) ?_
  refine stepStar_trans (ladder2 (2*k+3) 2 0) ?_
  rw [show 2+(2*k+3) = 2*k+5 from by omega, show 0+(2*k+3) = 2*k+3 from by omega]
  refine stepStar_trans (bDrain (2*k+3) (2*k+5) 1) ?_
  rw [show 1+(2*k+3) = 2*(k+2) from by omega]
  refine stepStar_trans (r4even (k+2) (2*k+5) 0) ?_
  rw [show 0+2*(k+2) = 2*k+4 from by omega]
  have h := drainC (2*k+4) 1 0
  rw [show 1+(2*k+4) = 2*k+5 from by omega] at h
  rw [show (2*(3*k+5)+2 : ℕ) = 0+3*(2*k+4) from by omega]
  exact h

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨1, 0, 0, 12, 0⟩) (by execute fm 33)
  apply progress_nonhalt_simple (fm := fm) Cf (false, 5)
  intro i
  obtain ⟨b, n⟩ := i
  cases b
  · exact ⟨(true, 3*n+3), macroXY n⟩
  · exact ⟨(false, 3*n+5), macroYX n⟩

end Sz23_694_unofficial_478
