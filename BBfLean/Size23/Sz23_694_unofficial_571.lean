import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #571: [77/30, 88/21, 9/2, 5/11, 7/3]

Vector representation:
```
-1 -1 -1  1  1
 3 -1  0 -1  1
-1  2  0  0  0
 0  0  1  0 -1
 0 -1  0  1  0
```

This Fractran program doesn't halt.

The orbit settles into the canonical family `(0, b, c, 0, 0)`, reachable from `c₀`
in one step at `(0, 2, 0, 0, 0)`. Writing `b = m + 2c + 2` (a slack carry `m` that
starts at `0`), one macro-cycle maps `(m, c) ↦ (m + 2, 2c + 1)`, i.e.
`(0, m+2c+2, c, 0, 0) ⊢⁺ (0, m+4c+6, 2c+1, 0, 0)`. Each cycle first fires R5 to seed
`d = 1`, then runs an interleaved `R2,R1,R1,R1` group-drain that transfers `c` (a base-2
odometer, `c ↦ 2c+1`) while accumulating into `a`; an R2 drain empties `d` into `a`, an
R3 drain empties `a` into `b`, and an R4 drain reloads `c` from `e`. Since both `c` and
the carry grow without bound and no reachable state is dead, the machine runs forever.

Author: Claude
Tokens used: 128893
-/

namespace Sz23_694_unofficial_571

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+3, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Single R2 step (fires when `c = 0`), valid for any leading register `a`. -/
theorem stepR2 (a b d e : ℕ) : (⟨a, b + 1, 0, d + 1, e⟩ : Q) [fm]⊢ ⟨a + 3, b, 0, d, e + 1⟩ := by
  rcases a with _ | a <;> rfl

/-- R4 drain: `e -> c`, when `a = d = 0`. -/
theorem r4drain : ∀ e b c, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c + e, 0, 0⟩ := by
  intro e; induction' e with e ih <;> intro b c
  · finish
  · step fm
    apply stepStar_trans (ih b (c + 1)); ring_nf; finish

/-- R3 drain: `a -> b` (2 per), when `c = d = 0`. -/
theorem r3drain : ∀ a b e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 2 * a, 0, 0, e⟩ := by
  intro a; induction' a with a ih <;> intro b e
  · finish
  · step fm
    apply stepStar_trans (ih (b + 2) e); ring_nf; finish

/-- R2 drain: `d -> a` (3 per), when `c = 0`. -/
theorem r2drain : ∀ k a b e, (⟨a, b + k, 0, k, e⟩ : Q) [fm]⊢* ⟨a + 3 * k, b, 0, 0, e + k⟩ := by
  intro k; induction' k with k ih <;> intro a b e
  · finish
  · apply stepStar_trans (step_stepStar (stepR2 a (b + k) k e))
    apply stepStar_trans (ih (a + 3) b (e + 1)); ring_nf; finish

/-- Group-drain: `n` super-rounds of `R2,R1,R1,R1`, each removing `(4,3)` from `(b,c)`. -/
theorem groupChain : ∀ n B D E r,
    (⟨0, B + 4 * n, 3 * n + r, D + 1, E⟩ : Q) [fm]⊢* ⟨0, B, r, D + 1 + 2 * n, E + 4 * n⟩ := by
  intro n; induction' n with n ih <;> intro B D E r
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · rw [show B + 4 * (n + 1) = B + 4 * n + 4 from by ring,
        show 3 * (n + 1) + r = 3 * n + r + 3 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih B (D + 2) (E + 4) r); ring_nf; finish

/-- The interleaved drain: R5 has already fired, so `d = 1` and we drain `c` to `0`. -/
theorem phase2 : ∀ m c,
    (⟨0, m + 2 * c + 1, c, 1, 0⟩ : Q) [fm]⊢* ⟨2 * c + 3, m, 0, 0, 2 * c + 1⟩ := by
  intro m c
  obtain ⟨n, r, hr3, rfl⟩ : ∃ n r, r < 3 ∧ c = 3 * n + r :=
    ⟨c / 3, c % 3, Nat.mod_lt c (by norm_num), by omega⟩
  interval_cases r
  · -- r = 0
    rw [show m + 2 * (3 * n + 0) + 1 = (m + 2 * n + 1) + 4 * n from by ring]
    apply stepStar_trans (groupChain n (m + 2 * n + 1) 0 0 0)
    rw [show (0 : ℕ) + 1 + 2 * n = 2 * n + 1 from by ring, show (0 : ℕ) + 4 * n = 4 * n from by ring]
    apply stepStar_trans (r2drain (2 * n + 1) 0 m (4 * n)); ring_nf; finish
  · -- r = 1
    rw [show m + 2 * (3 * n + 1) + 1 = (m + 2 * n + 3) + 4 * n from by ring]
    apply stepStar_trans (groupChain n (m + 2 * n + 3) 0 0 1)
    rw [show (0 : ℕ) + 1 + 2 * n = 2 * n + 1 from by ring, show (0 : ℕ) + 4 * n = 4 * n from by ring]
    step fm; step fm
    apply stepStar_trans (r2drain (2 * n + 1) 2 m (4 * n + 2)); ring_nf; finish
  · -- r = 2
    rw [show m + 2 * (3 * n + 2) + 1 = (m + 2 * n + 5) + 4 * n from by ring]
    apply stepStar_trans (groupChain n (m + 2 * n + 5) 0 0 2)
    rw [show (0 : ℕ) + 1 + 2 * n = 2 * n + 1 from by ring, show (0 : ℕ) + 4 * n = 4 * n from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (r2drain (2 * n + 2) 1 m (4 * n + 3)); ring_nf; finish

/-- Canonical→canonical macro: `(0, m+2c+2, c, 0, 0) ⊢⁺ (0, m+4c+6, 2c+1, 0, 0)`. -/
theorem cycle (m c : ℕ) :
    (⟨0, m + 2 * c + 2, c, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, m + 4 * c + 6, 2 * c + 1, 0, 0⟩ := by
  refine step_stepStar_stepPlus (by rfl) ?_
  apply stepStar_trans (phase2 m c)
  apply stepStar_trans (r3drain (2 * c + 3) m (2 * c + 1))
  rw [show m + 2 * (2 * c + 3) = m + 4 * c + 6 from by ring]
  apply stepStar_trans (r4drain (2 * c + 1) (m + 4 * c + 6) 0); ring_nf; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 2, 0, 0, 0⟩) (by unfold c₀; execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun i => (⟨0, i.1 + 2 * i.2 + 2, i.2, 0, 0⟩ : Q)) (0, 0)
  intro i; obtain ⟨m, c⟩ := i
  refine ⟨(m + 2, 2 * c + 1), ?_⟩
  rw [show (m + 2) + 2 * (2 * c + 1) + 2 = m + 4 * c + 6 from by ring]
  exact cycle m c

end Sz23_694_unofficial_571
