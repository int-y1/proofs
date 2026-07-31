import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #75: [1/45, 686/15, 3/49, 125/2, 3/5]

Vector representation:
```
 0 -2 -1  0
 1 -1 -1  3
 0  1  0 -2
-1  0  3  0
 0  1 -1  0
```

This Fractran program doesn't halt.

The canonical `(0,0,c,0)` return map is Collatz-like (with blow-ups such as `c=16 ↦ 368810`),
but widening the family with a small register-4 carry `e ∈ {0,1}` turns it into a clean
affine odometer: from `(0,0,C,e)` the machine pairs register 3 down into registers 1 and 4,
drains register 4 into register 2, runs phase-3 rounds, and finally drains register 1 back into
register 3, returning to `(0,0,C',e')` where `(C',e')` is an affine function of `C` determined by
`(e+C+1) mod 12`. Since every canonical state reaches another one with `C' ≥ 6`, it never halts.

Author: Claude
Tokens used: 221528
-/

namespace Sz23_694_unofficial_75

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c+1, d⟩ => some ⟨a+1, b, c, d+3⟩
  | ⟨a, b, c, d+2⟩ => some ⟨a, b+1, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b, c+3, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b+1, c, d⟩
  | _ => none

/-! ## Building-block phase lemmas -/

/-- Pairing chain: `R2,R3` repeated moves register 3 into register 1 and register 4. -/
theorem L_pair : ∀ m a d, (⟨a, 1, m, d⟩ : Q) [fm]⊢* ⟨a + m, 1, 0, d + m⟩ := by
  intro m; induction' m with m ih <;> intro a d
  · exact ⟨0, rfl⟩
  · step fm; step fm
    rw [show a + (m + 1) = (a + 1) + m from by ring, show d + (m + 1) = (d + 1) + m from by ring]
    exact ih (a + 1) (d + 1)

/-- Drain register 4 into register 2 via `R3` (register 3 empty). -/
theorem L_drain : ∀ k a b R d, d = R + 2 * k → (⟨a, b, 0, d⟩ : Q) [fm]⊢* ⟨a, b + k, 0, R⟩ := by
  intro k; induction' k with k ih <;> intro a b R d hd <;> subst hd
  · exact ⟨0, rfl⟩
  · rw [show R + 2 * (k + 1) = (R + 2 * k) + 2 from by ring]
    step fm
    rw [show b + (k + 1) = (b + 1) + k from by ring]
    exact ih a (b + 1) R (R + 2 * k) rfl

/-- One round of phase 3: `R4` then three `R1`, consuming one unit of reg 1 and six of reg 2. -/
theorem L_round : ∀ R, R ≤ 1 → ∀ q af s A B, A = af + q → B = s + 6 * q →
    (⟨A, B, 0, R⟩ : Q) [fm]⊢* ⟨af, s, 0, R⟩ := by
  intro R hR
  obtain rfl | rfl : R = 0 ∨ R = 1 := by omega
  · intro q; induction' q with q ih <;> intro af s A B hA hB <;> subst hA <;> subst hB
    · exact ⟨0, rfl⟩
    · rw [show af + (q + 1) = (af + q) + 1 from by ring,
        show s + 6 * (q + 1) = (s + 6 * q) + 6 from by ring]
      step fm; step fm; step fm; step fm
      exact ih af s (af + q) (s + 6 * q) rfl rfl
  · intro q; induction' q with q ih <;> intro af s A B hA hB <;> subst hA <;> subst hB
    · exact ⟨0, rfl⟩
    · rw [show af + (q + 1) = (af + q) + 1 from by ring,
        show s + 6 * (q + 1) = (s + 6 * q) + 6 from by ring]
      step fm; step fm; step fm; step fm
      exact ih af s (af + q) (s + 6 * q) rfl rfl

/-- Final drain of register 1 into register 3 (registers 2 empty, reg 4 small). -/
theorem L_adrain : ∀ R, R ≤ 1 → ∀ p c, (⟨p, 0, c, R⟩ : Q) [fm]⊢* ⟨0, 0, c + 3 * p, R⟩ := by
  intro R hR
  obtain rfl | rfl : R = 0 ∨ R = 1 := by omega
  · intro p; induction' p with p ih <;> intro c
    · exact ⟨0, rfl⟩
    · step fm
      rw [show c + 3 * (p + 1) = (c + 3) + 3 * p from by ring]
      exact ih (c + 3)
  · intro p; induction' p with p ih <;> intro c
    · exact ⟨0, rfl⟩
    · step fm
      rw [show c + 3 * (p + 1) = (c + 3) + 3 * p from by ring]
      exact ih (c + 3)

/-! ## The twelve phase-3 tails, indexed by `(s, r)` with `s = B mod 6`, `r` the reg-4 carry. -/

theorem TAIL_0_0 : ∀ a, (⟨a + 1, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 + 3 * a, 0⟩ := by
  intro a; step fm; exact L_adrain 0 (by norm_num) a 3

theorem TAIL_2_0 : ∀ a, (⟨a + 1, 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 + 3 * a, 0⟩ := by
  intro a; step fm; step fm; exact L_adrain 0 (by norm_num) a 2

theorem TAIL_4_0 : ∀ a, (⟨a + 1, 4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1 + 3 * a, 0⟩ := by
  intro a; step fm; step fm; step fm; exact L_adrain 0 (by norm_num) a 1

theorem TAIL_3_0 : ∀ a, (⟨a + 1, 3, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 + 3 * (a + 1), 0⟩ := by
  intro a
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  exact L_adrain 0 (by norm_num) (a + 1) 2

theorem TAIL_1_0 : ∀ a, (⟨a + 1, 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 + 3 * (a + 2), 1⟩ := by
  intro a
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  exact L_adrain 1 (by norm_num) (a + 2) 2

theorem TAIL_5_0 : ∀ a, (⟨a + 1, 5, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 + 3 * (a + 3), 0⟩ := by
  intro a
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm
  exact L_adrain 0 (by norm_num) (a + 3) 2

theorem TAIL_0_1 : ∀ a, (⟨a + 1, 0, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 3 + 3 * a, 1⟩ := by
  intro a; step fm; exact L_adrain 1 (by norm_num) a 3

theorem TAIL_2_1 : ∀ a, (⟨a + 1, 2, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2 + 3 * a, 1⟩ := by
  intro a; step fm; step fm; exact L_adrain 1 (by norm_num) a 2

theorem TAIL_4_1 : ∀ a, (⟨a + 1, 4, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 1 + 3 * a, 1⟩ := by
  intro a; step fm; step fm; step fm; exact L_adrain 1 (by norm_num) a 1

theorem TAIL_3_1 : ∀ a, (⟨a + 1, 3, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2 + 3 * (a + 1), 1⟩ := by
  intro a
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  exact L_adrain 1 (by norm_num) (a + 1) 2

theorem TAIL_5_1 : ∀ a, (⟨a + 1, 5, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2 + 3 * a, 0⟩ := by
  intro a
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  exact L_adrain 0 (by norm_num) a 2

theorem TAIL_1_1 : ∀ a, (⟨a + 1, 1, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2 + 3 * (a + 3), 0⟩ := by
  intro a
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  exact L_adrain 0 (by norm_num) (a + 3) 2

/-- Macro from a post-pairing state `(n,1,0,D)` to the next canonical state, dispatching on
`D mod 12`. -/
theorem CORE : ∀ D n, D ≤ n + 1 → 5 ≤ n →
    ∃ n' e', e' ≤ 1 ∧ 5 ≤ n' ∧ (⟨n, 1, 0, D⟩ : Q) [fm]⊢* ⟨0, 0, n' + 1, e'⟩ := by
  intro D n hD hn
  obtain ⟨w, i, hi, rfl⟩ : ∃ w i, i < 12 ∧ D = 12 * w + i :=
    ⟨D / 12, D % 12, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases i
  · -- i = 0
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 0) := ⟨n - 1 - (w + 0), by omega⟩
    refine ⟨1 + 3 * (af0 + 2), 1, by omega, by omega, ?_⟩
    rw [show 1 + 3 * (af0 + 2) + 1 = 2 + 3 * (af0 + 2) from by ring]
    apply stepStar_trans (L_drain (6 * w + 0) (af0 + 1 + (w + 0)) 1 0 (12 * w + 0) (by omega))
    apply stepStar_trans (L_round 0 (by norm_num) (w + 0) (af0 + 1) 1
      (af0 + 1 + (w + 0)) (1 + (6 * w + 0)) (by omega) (by omega))
    exact TAIL_1_0 af0
  · -- i = 1
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 0) := ⟨n - 1 - (w + 0), by omega⟩
    refine ⟨1 + 3 * (af0 + 3), 0, by omega, by omega, ?_⟩
    rw [show 1 + 3 * (af0 + 3) + 1 = 2 + 3 * (af0 + 3) from by ring]
    apply stepStar_trans (L_drain (6 * w + 0) (af0 + 1 + (w + 0)) 1 1 (12 * w + 1) (by omega))
    apply stepStar_trans (L_round 1 (by norm_num) (w + 0) (af0 + 1) 1
      (af0 + 1 + (w + 0)) (1 + (6 * w + 0)) (by omega) (by omega))
    exact TAIL_1_1 af0
  · -- i = 2
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 0) := ⟨n - 1 - (w + 0), by omega⟩
    refine ⟨1 + 3 * af0, 0, by omega, by omega, ?_⟩
    rw [show 1 + 3 * af0 + 1 = 2 + 3 * af0 from by ring]
    apply stepStar_trans (L_drain (6 * w + 1) (af0 + 1 + (w + 0)) 1 0 (12 * w + 2) (by omega))
    apply stepStar_trans (L_round 0 (by norm_num) (w + 0) (af0 + 1) 2
      (af0 + 1 + (w + 0)) (1 + (6 * w + 1)) (by omega) (by omega))
    exact TAIL_2_0 af0
  · -- i = 3
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 0) := ⟨n - 1 - (w + 0), by omega⟩
    refine ⟨1 + 3 * af0, 1, by omega, by omega, ?_⟩
    rw [show 1 + 3 * af0 + 1 = 2 + 3 * af0 from by ring]
    apply stepStar_trans (L_drain (6 * w + 1) (af0 + 1 + (w + 0)) 1 1 (12 * w + 3) (by omega))
    apply stepStar_trans (L_round 1 (by norm_num) (w + 0) (af0 + 1) 2
      (af0 + 1 + (w + 0)) (1 + (6 * w + 1)) (by omega) (by omega))
    exact TAIL_2_1 af0
  · -- i = 4
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 0) := ⟨n - 1 - (w + 0), by omega⟩
    refine ⟨1 + 3 * (af0 + 1), 0, by omega, by omega, ?_⟩
    rw [show 1 + 3 * (af0 + 1) + 1 = 2 + 3 * (af0 + 1) from by ring]
    apply stepStar_trans (L_drain (6 * w + 2) (af0 + 1 + (w + 0)) 1 0 (12 * w + 4) (by omega))
    apply stepStar_trans (L_round 0 (by norm_num) (w + 0) (af0 + 1) 3
      (af0 + 1 + (w + 0)) (1 + (6 * w + 2)) (by omega) (by omega))
    exact TAIL_3_0 af0
  · -- i = 5
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 0) := ⟨n - 1 - (w + 0), by omega⟩
    refine ⟨1 + 3 * (af0 + 1), 1, by omega, by omega, ?_⟩
    rw [show 1 + 3 * (af0 + 1) + 1 = 2 + 3 * (af0 + 1) from by ring]
    apply stepStar_trans (L_drain (6 * w + 2) (af0 + 1 + (w + 0)) 1 1 (12 * w + 5) (by omega))
    apply stepStar_trans (L_round 1 (by norm_num) (w + 0) (af0 + 1) 3
      (af0 + 1 + (w + 0)) (1 + (6 * w + 2)) (by omega) (by omega))
    exact TAIL_3_1 af0
  · -- i = 6
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 0) := ⟨n - 1 - (w + 0), by omega⟩
    refine ⟨3 * af0, 0, by omega, by omega, ?_⟩
    rw [show 3 * af0 + 1 = 1 + 3 * af0 from by ring]
    apply stepStar_trans (L_drain (6 * w + 3) (af0 + 1 + (w + 0)) 1 0 (12 * w + 6) (by omega))
    apply stepStar_trans (L_round 0 (by norm_num) (w + 0) (af0 + 1) 4
      (af0 + 1 + (w + 0)) (1 + (6 * w + 3)) (by omega) (by omega))
    exact TAIL_4_0 af0
  · -- i = 7
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 0) := ⟨n - 1 - (w + 0), by omega⟩
    refine ⟨3 * af0, 1, by omega, by omega, ?_⟩
    rw [show 3 * af0 + 1 = 1 + 3 * af0 from by ring]
    apply stepStar_trans (L_drain (6 * w + 3) (af0 + 1 + (w + 0)) 1 1 (12 * w + 7) (by omega))
    apply stepStar_trans (L_round 1 (by norm_num) (w + 0) (af0 + 1) 4
      (af0 + 1 + (w + 0)) (1 + (6 * w + 3)) (by omega) (by omega))
    exact TAIL_4_1 af0
  · -- i = 8
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 0) := ⟨n - 1 - (w + 0), by omega⟩
    refine ⟨1 + 3 * (af0 + 3), 0, by omega, by omega, ?_⟩
    rw [show 1 + 3 * (af0 + 3) + 1 = 2 + 3 * (af0 + 3) from by ring]
    apply stepStar_trans (L_drain (6 * w + 4) (af0 + 1 + (w + 0)) 1 0 (12 * w + 8) (by omega))
    apply stepStar_trans (L_round 0 (by norm_num) (w + 0) (af0 + 1) 5
      (af0 + 1 + (w + 0)) (1 + (6 * w + 4)) (by omega) (by omega))
    exact TAIL_5_0 af0
  · -- i = 9
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 0) := ⟨n - 1 - (w + 0), by omega⟩
    refine ⟨1 + 3 * af0, 0, by omega, by omega, ?_⟩
    rw [show 1 + 3 * af0 + 1 = 2 + 3 * af0 from by ring]
    apply stepStar_trans (L_drain (6 * w + 4) (af0 + 1 + (w + 0)) 1 1 (12 * w + 9) (by omega))
    apply stepStar_trans (L_round 1 (by norm_num) (w + 0) (af0 + 1) 5
      (af0 + 1 + (w + 0)) (1 + (6 * w + 4)) (by omega) (by omega))
    exact TAIL_5_1 af0
  · -- i = 10
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 1) := ⟨n - 1 - (w + 1), by omega⟩
    refine ⟨2 + 3 * af0, 0, by omega, by omega, ?_⟩
    rw [show 2 + 3 * af0 + 1 = 3 + 3 * af0 from by ring]
    apply stepStar_trans (L_drain (6 * w + 5) (af0 + 1 + (w + 1)) 1 0 (12 * w + 10) (by omega))
    apply stepStar_trans (L_round 0 (by norm_num) (w + 1) (af0 + 1) 0
      (af0 + 1 + (w + 1)) (1 + (6 * w + 5)) (by omega) (by omega))
    exact TAIL_0_0 af0
  · -- i = 11
    obtain ⟨af0, rfl⟩ : ∃ af0, n = af0 + 1 + (w + 1) := ⟨n - 1 - (w + 1), by omega⟩
    refine ⟨2 + 3 * af0, 1, by omega, by omega, ?_⟩
    rw [show 2 + 3 * af0 + 1 = 3 + 3 * af0 from by ring]
    apply stepStar_trans (L_drain (6 * w + 5) (af0 + 1 + (w + 1)) 1 1 (12 * w + 11) (by omega))
    apply stepStar_trans (L_round 1 (by norm_num) (w + 1) (af0 + 1) 0
      (af0 + 1 + (w + 1)) (1 + (6 * w + 5)) (by omega) (by omega))
    exact TAIL_0_1 af0

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 14, 0⟩ : Q)) (by execute fm 34)
  apply progress_nonhalt (P := fun q => ∃ n e, q = (⟨0, 0, n + 1, e⟩ : Q) ∧ e ≤ 1 ∧ 5 ≤ n)
  · rintro q ⟨n, e, rfl, he, hn⟩
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · obtain ⟨n', e', he', hn', hchain⟩ := CORE n n (by omega) hn
      refine ⟨⟨0, 0, n' + 1, e'⟩, ⟨n', e', rfl, he', hn'⟩, ?_⟩
      refine step_stepStar_stepPlus (c₂ := ⟨0, 1, n, 0⟩) rfl ?_
      refine stepStar_trans ?_ hchain
      have h := L_pair n 0 0
      rwa [Nat.zero_add] at h
    · obtain ⟨n', e', he', hn', hchain⟩ := CORE (1 + n) n (by omega) hn
      refine ⟨⟨0, 0, n' + 1, e'⟩, ⟨n', e', rfl, he', hn'⟩, ?_⟩
      refine step_stepStar_stepPlus (c₂ := ⟨0, 1, n, 1⟩) rfl ?_
      refine stepStar_trans ?_ hchain
      have h := L_pair n 0 1
      rwa [Nat.zero_add] at h
  · exact ⟨13, 0, rfl, by norm_num, by norm_num⟩
