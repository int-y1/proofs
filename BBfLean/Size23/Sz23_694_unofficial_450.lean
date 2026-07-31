import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #450: [63/10, 4/33, 847/2, 25/7, 3/5]

Vector representation:
```
-1  2 -1  1  0
 2 -1  0  0 -1
-1  0  0  1  2
 0  0  2 -1  0
 0  1 -1  0  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,0,D,E)` (only the primes for `d` and `e` loaded) obeying the clean
affine recurrence `D ↦ 8D-2`, `E ↦ 8D+E-1`, starting from `(0,0,0,1,2)`. Each round
first empties `d` into `c` (rule R4 moves one unit of `d` to two units of `c`, giving
`c = 2D`), fires `R5` once to seed `b`, and then runs an interleaved excursion. The
excursion splits into a `c`-draining phase (repeating the super-round `R2,R1,R1`,
which conserves `c+d` and `a+d+2e` while lowering `c` by two per block) followed by a
final drain over rules `R2,R3` (with `c = 0`) whose conserved quantities
`K = a-3d+2e` and `J = b+2d-e` pin down the next canonical state
`(0,0,0,a+2b+d,2a+3b+e)`. That drain is a single strong induction on the measure
`a+3b`, which drops by exactly one per `R2`/`R3` step, guarded by
`1 ≤ a ∨ 1 ≤ e ∨ b = 0` so a firing rule is always available. Since `E - D = E' `
grows (`E' - D' = E + 1 ≥ 1`) and `E ≥ D + 1` holds initially, both `D` and `E` grow
without bound and the machine loops forever.

Author: Claude (Opus 4.8)
Tokens used: 137732
-/

namespace Sz23_694_unofficial_450

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- R1: `a,c ≥ 1`, pumps `b` and `d`. -/
theorem R1step : ∀ a b c d e, ((a+1, b, c+1, d, e) : Q) [fm]⊢ (a, b+2, c, d+1, e) := by
  intro a b c d e; rfl

/-- R2 with `a = 0` (so R1 cannot fire). -/
theorem R2step_a0 : ∀ b c d e, ((0, b+1, c, d, e+1) : Q) [fm]⊢ (2, b, c, d, e) := by
  intro b c d e; rcases c <;> rfl

/-- R2 with `c = 0` (so R1 cannot fire regardless of `a`). -/
theorem R2step_c0 : ∀ a b d e, ((a, b+1, 0, d, e+1) : Q) [fm]⊢ (a+2, b, 0, d, e) := by
  intro a b d e; rcases a <;> rfl

/-- R3 with `b = 0`, `c = 0` (so R1,R2 cannot fire). -/
theorem R3step_b0 : ∀ a d e, ((a+1, 0, 0, d, e) : Q) [fm]⊢ (a, 0, 0, d+1, e+2) := by
  intro a d e; rcases e <;> rfl

/-- R3 with `c = 0`, `e = 0` (so R1,R2 cannot fire). -/
theorem R3step_e0 : ∀ a b d, ((a+1, b, 0, d, 0) : Q) [fm]⊢ (a, b, 0, d+1, 2) := by
  intro a b d; rcases b <;> rfl

/-- R4 step: move one unit from `d` to two units of `c` (used only when `a=b=0`). -/
theorem R4step : ∀ c d e, ((0, 0, c, d+1, e) : Q) [fm]⊢ (0, 0, c+2, d, e) := by
  intro c d e; rfl

/-- R5 step: `c ≥ 1`, `a=b=d=0`, move one unit from `c` to `b`. -/
theorem R5step : ∀ c e, ((0, 0, c+1, 0, e) : Q) [fm]⊢ (0, 1, c, 0, e) := by
  intro c e; rfl

/-- Phase 0: empty `d` into `c` (one `d` becomes two `c`). -/
theorem R4chain : ∀ n c d e, ((0, 0, c, d+n, e) : Q) [fm]⊢* (0, 0, c+2*n, d, e) := by
  intro n; induction' n with n ih <;> intro c d e
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show d+(n+1) = (d+n)+1 from by ring]
    refine stepStar_trans (step_stepStar (R4step c (d+n) e)) ?_
    rw [show c+2*(n+1) = (c+2)+2*n from by ring]
    exact ih (c+2) d e

/-- Phase 2 core: `k` super-rounds `R2,R1,R1`, each conserving `c+d` and `a+d+2e`
while lowering `c` by two, raising `b` by three and `d` by two. -/
theorem blockchain : ∀ k b c d e, 1 ≤ b →
    ((0, b, c+2*k, d, e+k) : Q) [fm]⊢* (0, b+3*k, c, d+2*k, e) := by
  intro k; induction' k with k ih <;> intro b c d e hb
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · obtain ⟨b', rfl⟩ : ∃ x, b = x+1 := ⟨b-1, by omega⟩
    rw [show c+2*(k+1) = (c+2*k+1)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    refine stepStar_trans (step_stepStar (R2step_a0 b' ((c+2*k+1)+1) d (e+k))) ?_
    refine stepStar_trans (step_stepStar (R1step 1 b' (c+2*k+1) d (e+k))) ?_
    refine stepStar_trans (step_stepStar (R1step 0 (b'+2) (c+2*k) (d+1) (e+k))) ?_
    have h := ih (b'+4) c (d+2) e (by omega)
    rw [show (b'+1)+3*(k+1) = (b'+4)+3*k from by ring,
        show d+2*(k+1) = (d+2)+2*k from by ring]
    exact h

/-- Phase 3/4 drain over rules `R2,R3` with `c = 0`. `R2`/`R3` preserve
`K = a-3d+2e` and `J = b+2d-e`, and each drops the measure `a+3b` by exactly one.
The guard `1 ≤ a ∨ 1 ≤ e ∨ b = 0` keeps a firing rule available, so the orbit lands
on the canonical state `(0,0,0,a+2b+d,2a+3b+e)`. -/
theorem drain : ∀ M a b d e, a + 3*b ≤ M → (1 ≤ a ∨ 1 ≤ e ∨ b = 0) →
    ((a, b, 0, d, e) : Q) [fm]⊢* (0, 0, 0, a+2*b+d, 2*a+3*b+e) := by
  intro M
  induction M with
  | zero =>
    intro a b d e hM _
    obtain ⟨ha, hb⟩ : a = 0 ∧ b = 0 := by omega
    subst ha; subst hb
    rw [show 0+2*0+d = d from by ring, show 2*0+3*0+e = e from by ring]; finish
  | succ M ih =>
    intro a b d e hM hguard
    by_cases hT : a = 0 ∧ b = 0
    · obtain ⟨ha, hb⟩ := hT; subst ha; subst hb
      rw [show 0+2*0+d = d from by ring, show 2*0+3*0+e = e from by ring]; finish
    · by_cases ha : 1 ≤ a
      · by_cases hbe : 1 ≤ b ∧ 1 ≤ e
        · obtain ⟨hb1, he1⟩ := hbe
          obtain ⟨b', rfl⟩ : ∃ x, b = x+1 := ⟨b-1, by omega⟩
          obtain ⟨e', rfl⟩ : ∃ x, e = x+1 := ⟨e-1, by omega⟩
          refine stepStar_trans (step_stepStar (R2step_c0 a b' d e')) ?_
          rw [show a+2*(b'+1)+d = (a+2)+2*b'+d from by ring,
              show 2*a+3*(b'+1)+(e'+1) = 2*(a+2)+3*b'+e' from by ring]
          exact ih (a+2) b' d e' (by omega) (by omega)
        · obtain ⟨a', rfl⟩ : ∃ x, a = x+1 := ⟨a-1, by omega⟩
          rcases (by omega : b = 0 ∨ e = 0) with hb0 | he0
          · subst hb0
            refine stepStar_trans (step_stepStar (R3step_b0 a' d e)) ?_
            rw [show (a'+1)+2*0+d = a'+2*0+(d+1) from by ring,
                show 2*(a'+1)+3*0+e = 2*a'+3*0+(e+2) from by ring]
            exact ih a' 0 (d+1) (e+2) (by omega) (by omega)
          · subst he0
            refine stepStar_trans (step_stepStar (R3step_e0 a' b d)) ?_
            rw [show (a'+1)+2*b+d = a'+2*b+(d+1) from by ring,
                show 2*(a'+1)+3*b+0 = 2*a'+3*b+2 from by ring]
            exact ih a' b (d+1) 2 (by omega) (by omega)
      · have ha0 : a = 0 := by omega
        subst ha0
        have hb1 : 1 ≤ b := by by_contra h; exact hT ⟨rfl, by omega⟩
        have he1 : 1 ≤ e := by
          rcases hguard with h | h | h
          · omega
          · exact h
          · omega
        obtain ⟨b', rfl⟩ : ∃ x, b = x+1 := ⟨b-1, by omega⟩
        obtain ⟨e', rfl⟩ : ∃ x, e = x+1 := ⟨e-1, by omega⟩
        refine stepStar_trans (step_stepStar (R2step_a0 b' 0 d e')) ?_
        rw [show 0+2*(b'+1)+d = 2+2*b'+d from by ring,
            show 2*0+3*(b'+1)+(e'+1) = 2*2+3*b'+e' from by ring]
        exact ih 2 b' d e' (by omega) (by omega)

/-- One canonical macro-step for the recurrence `D ↦ 8D-2`, `E ↦ 8D+E-1`, written
with `D = Dp+1` and `E = Dp+2+g` (so `E ≥ D+1` is automatic). -/
theorem macro_step : ∀ Dp g,
    ((0, 0, 0, Dp+1, Dp+2+g) : Q) [fm]⊢⁺ (0, 0, 0, 8*Dp+6, 9*Dp+9+g) := by
  intro Dp g
  have p0 : ((0, 0, 0, Dp+1, Dp+2+g) : Q) [fm]⊢* (0, 0, 2*Dp+2, 0, Dp+2+g) := by
    have h := R4chain (Dp+1) 0 0 (Dp+2+g)
    rw [show (0:ℕ)+(Dp+1) = Dp+1 from by ring, show (0:ℕ)+2*(Dp+1) = 2*Dp+2 from by ring] at h
    exact h
  have p1 : ((0, 0, 2*Dp+2, 0, Dp+2+g) : Q) [fm]⊢ (0, 1, 2*Dp+1, 0, Dp+2+g) := by
    have h := R5step (2*Dp+1) (Dp+2+g)
    rw [show (2*Dp+1)+1 = 2*Dp+2 from by ring] at h
    exact h
  have pblk : ((0, 1, 2*Dp+1, 0, Dp+2+g) : Q) [fm]⊢* (0, 3*Dp+1, 1, 2*Dp, g+2) := by
    have h := blockchain Dp 1 1 0 (g+2) (by omega)
    rw [show (1:ℕ)+2*Dp = 2*Dp+1 from by ring, show (g+2)+Dp = Dp+2+g from by ring,
        show (1:ℕ)+3*Dp = 3*Dp+1 from by ring, show (0:ℕ)+2*Dp = 2*Dp from by ring] at h
    exact h
  have pt1 : ((0, 3*Dp+1, 1, 2*Dp, g+2) : Q) [fm]⊢ (2, 3*Dp, 1, 2*Dp, g+1) := by
    have h := R2step_a0 (3*Dp) 1 (2*Dp) (g+1)
    rw [show (g+1)+1 = g+2 from by ring] at h
    exact h
  have pt2 : ((2, 3*Dp, 1, 2*Dp, g+1) : Q) [fm]⊢ (1, 3*Dp+2, 0, 2*Dp+1, g+1) := by
    have h := R1step 1 (3*Dp) 0 (2*Dp) (g+1)
    simpa using h
  have pdr : ((1, 3*Dp+2, 0, 2*Dp+1, g+1) : Q) [fm]⊢* (0, 0, 0, 8*Dp+6, 9*Dp+9+g) := by
    have h := drain (1+3*(3*Dp+2)) 1 (3*Dp+2) (2*Dp+1) (g+1) (by omega) (by omega)
    rw [show 1+2*(3*Dp+2)+(2*Dp+1) = 8*Dp+6 from by ring,
        show 2*1+3*(3*Dp+2)+(g+1) = 9*Dp+9+g from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus p0 ?_
  refine step_stepPlus_stepPlus p1 ?_
  refine stepStar_stepPlus_stepPlus pblk ?_
  refine step_stepPlus_stepPlus pt1 ?_
  exact step_stepStar_stepPlus pt2 pdr

theorem nonhalt : ¬halts fm c₀ := by
  have hboot : c₀ [fm]⊢* ((0, 0, 0, 1, 2) : Q) := ⟨1, rfl⟩
  apply stepStar_not_halts_not_halts hboot
  apply progress_nonhalt_simple (C := fun p : ℕ × ℕ => ((0, 0, 0, p.1+1, p.1+2+p.2) : Q)) (0, 0)
  intro p
  obtain ⟨Dp, g⟩ := p
  refine ⟨(8*Dp+5, Dp+g+2), ?_⟩
  show ((0, 0, 0, Dp+1, Dp+2+g) : Q) [fm]⊢⁺ (0, 0, 0, (8*Dp+5)+1, (8*Dp+5)+2+(Dp+g+2))
  rw [show (8*Dp+5)+1 = 8*Dp+6 from by ring, show (8*Dp+5)+2+(Dp+g+2) = 9*Dp+9+g from by ring]
  exact macro_step Dp g

end Sz23_694_unofficial_450
