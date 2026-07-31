import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #41: [1/15, 9/77, 49/3, 2/7, 275/2, 7/5]

Vector representation:
```
 0 -1 -1  0  0
 0  2  0 -1 -1
 0 -1  0  2  0
 1  0  0 -1  0
-1  0  2  0  1
 0  0 -1  1  0
```

This Fractran program doesn't halt.

The orbit passes through canonical states `(0,0,0,D,0)` where `D` is never a
multiple of `3`. Each cycle drains `d` into `a` (R4), then `a` into `c`/`e`
(R5), then runs a `c`-round chain (R6,R2,R1,R1) that removes `3` from `c` and
`1` from `e` per round, and finishes with a `b`/`d`/`e` sub-drain. The net
effect advances `D` by `2` when `D ≡ 2 (mod 3)` and by `1` when `D ≡ 1 (mod 3)`,
so the canonical family `(0,0,0,3k+1,0)` maps to `(0,0,0,3(k+1)+1,0)` forever.

Author: Claude
Tokens used: 105169
-/

namespace Sz23_694_unofficial_41

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- d-drain: R4 repeatedly moves `n` from `d` into `a`. -/
theorem d_drain : ∀ n a, (⟨a, 0, 0, n, 0⟩ : Q) [fm]⊢* ⟨a+n, 0, 0, 0, 0⟩ := by
  intro n
  induction' n with n ih <;> intro a
  · finish
  · step fm
    rw [show a+(n+1) = (a+1)+n from by ring]
    exact ih (a+1)

/-- a-drain: R5 repeatedly moves `n` from `a` into `c` (doubled) and `e`. -/
theorem a_drain : ∀ n c e, (⟨n, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+2*n, 0, e+n⟩ := by
  intro n
  induction' n with n ih <;> intro c e
  · finish
  · step fm
    rw [show c+2*(n+1) = (c+2)+2*n from by ring, show e+(n+1) = (e+1)+n from by ring]
    exact ih (c+2) (e+1)

/-- c-round chain: each round (R6,R2,R1,R1) removes `3` from `c` and `1` from `e`. -/
theorem c_rounds : ∀ n c e, (⟨0, 0, c+3*n, 0, e+n⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e⟩ := by
  intro n
  induction' n with n ih <;> intro c e
  · finish
  · rw [show c+3*(n+1) = (c+3*n)+3 from by ring, show e+(n+1) = (e+n)+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c e

/-- Sub-drain base (`e = 0`): R3 repeatedly moves `b` into `d`. -/
theorem subdrain_base : ∀ b d, (⟨0, b+1, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2*(b+1), 0⟩ := by
  intro b
  induction' b with b ih <;> intro d
  · step fm
    rw [show d+2*(0+1) = d+2 from by ring]
    finish
  · step fm
    rw [show d+2*(b+1+1) = (d+2)+2*(b+1) from by ring]
    exact ih (d+2)

/-- Sub-drain: from `(0,b+1,0,d,e)`, R3/R2 interplay reaches `(0,0,0,d+2(b+1)+3e,0)`. -/
theorem subdrain : ∀ e b d,
    (⟨0, b+1, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2*(b+1)+3*e, 0⟩ := by
  intro e
  induction' e with e ih <;> intro b d
  · rw [show d+2*(b+1)+3*0 = d+2*(b+1) from by ring]
    exact subdrain_base b d
  · rcases d with _ | d
    · step fm; step fm
      rw [show (0:ℕ)+2*(b+1)+3*(e+1) = 1+2*((b+1)+1)+3*e from by ring]
      exact ih (b+1) 1
    · step fm
      rw [show (d+1)+2*(b+1)+3*(e+1) = d+2*((b+2)+1)+3*e from by ring]
      exact ih (b+2) d

/-- Cycle from `D ≡ 1 (mod 3)`: `(0,0,0,3k+1,0) ⊢⁺ (0,0,0,3k+2,0)`. -/
theorem cycle1 (k : ℕ) : (⟨0, 0, 0, 3*k+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*k+2, 0⟩ := by
  step fm
  apply stepStar_trans (d_drain (3*k) 1)
  rw [show 1+3*k = 3*k+1 from by ring]
  apply stepStar_trans (a_drain (3*k+1) 0 0)
  rw [show (0:ℕ)+2*(3*k+1) = 2+3*(2*k) from by ring, show (0:ℕ)+(3*k+1) = (k+1)+2*k from by ring]
  apply stepStar_trans (c_rounds (2*k) 2 (k+1))
  step fm; step fm; step fm
  rw [show (3*k+2:ℕ) = 0+2*(0+1)+3*k from by ring]
  exact subdrain k 0 0

/-- Cycle from `D ≡ 2 (mod 3)`: `(0,0,0,3k+2,0) ⊢⁺ (0,0,0,3k+4,0)`. -/
theorem cycle2 (k : ℕ) : (⟨0, 0, 0, 3*k+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*k+4, 0⟩ := by
  step fm
  apply stepStar_trans (d_drain (3*k+1) 1)
  rw [show 1+(3*k+1) = 3*k+2 from by ring]
  apply stepStar_trans (a_drain (3*k+2) 0 0)
  rw [show (0:ℕ)+2*(3*k+2) = 1+3*(2*k+1) from by ring,
      show (0:ℕ)+(3*k+2) = (k+1)+(2*k+1) from by ring]
  apply stepStar_trans (c_rounds (2*k+1) 1 (k+1))
  step fm; step fm
  rw [show (3*k+4:ℕ) = 0+2*(1+1)+3*k from by ring]
  exact subdrain k 1 0

/-- Combined macro advancing the canonical family by one index. -/
theorem macro_step (k : ℕ) :
    (⟨0, 0, 0, 3*k+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*(k+1)+1, 0⟩ := by
  apply stepPlus_trans (cycle1 k)
  rw [show 3*(k+1)+1 = 3*k+4 from by ring]
  exact cycle2 k

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 4, 0⟩)
  · unfold c₀; execute fm 17
  · refine progress_nonhalt_simple (fun k => (⟨0, 0, 0, 3*k+1, 0⟩ : Q)) 1 (fun i => ⟨i+1, ?_⟩)
    exact macro_step i

end Sz23_694_unofficial_41
