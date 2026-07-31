import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #559: [77/15, 297/14, 22/3, 5/11, 21/2]

Vector representation:
```
 0 -1 -1  1  1
-1  3  0 -1  1
 1 -1  0  0  1
 0  0  1  0 -1
-1  1  0  1  0
```

This Fractran program doesn't halt. From `c₀` the orbit reaches the canonical family
`(a,0,0,0,e)` (first at `(3,0,0,0,5)`). On this family one macro-round runs
`(a,0,0,0,e) ⊢⁺ (a+e+2, 0, 0, 0, 4e+5)`: register `e` is first poured into `c` (rule R4),
then an interleaved `R5,R1,(R2 R1³)*` phase multiplies the size by roughly `4` while a
residue-selected tail (`(e-1) mod 3`) and a final `R2 (R3³)` drain empty `b,c,d`. The
quantity `a+b+c+2d` is conserved and `b+4c+4d` strictly decreases by one each step, so
the round terminates. The invariant `3a ≥ e+3` is preserved (`3a' = 3a - e + 1 ≥ e+3`
once `e ≥ 1`), so the orbit grows without bound and never halts.

Author: Claude
Tokens used: 153887
-/

namespace Sz23_694_unofficial_559

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- Phase 1: pour `e` into `c` using rule R4. -/
theorem phase1 : ∀ n a c, (⟨a, 0, c, 0, n⟩ : Q) [fm]⊢* ⟨a, 0, c + n, 0, 0⟩ := by
  intro n
  induction' n with n ih <;> intro a c
  · finish
  · step fm
    apply stepStar_trans (ih a (c + 1))
    rw [show c + 1 + n = c + (n + 1) from by ring]; finish

/-- One round `R2, R1, R1, R1`: drops `a` by 1 and `c` by 3, iterated `k` times. -/
theorem roundLem : ∀ k α γ δ ε,
    (⟨α + k, 0, γ + 3 * k, δ + 1, ε⟩ : Q) [fm]⊢* ⟨α, 0, γ, δ + 1 + 2 * k, ε + 4 * k⟩ := by
  intro k
  induction' k with k ih <;> intro α γ δ ε
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show α + (k + 1) = (α + k) + 1 from by ring,
        show γ + 3 * (k + 1) = ((γ + 3 * k + 2) + 1) from by ring]
    step fm
    step fm
    step fm
    step fm
    apply stepStar_trans (ih α γ (δ + 2) (ε + 4))
    rw [show δ + 2 + 1 + 2 * k = δ + 1 + 2 * (k + 1) from by ring,
        show ε + 4 + 4 * k = ε + 4 * (k + 1) from by ring]
    finish

/-- Drain `b` into `a` with rule R3 (when `c = d = 0`). -/
theorem bChain : ∀ b a e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + b, 0, 0, 0, e + b⟩ := by
  intro b
  induction' b with b ih <;> intro a e
  · finish
  · step fm
    apply stepStar_trans (ih (a + 1) (e + 1))
    rw [show a + 1 + b = a + (b + 1) from by ring,
        show e + 1 + b = e + (b + 1) from by ring]
    finish

/-- Drain the `c = 0` region: alternating `R2`/`R3` empties `b` and `d` into `a`, `e`. -/
theorem drainC0 : ∀ M a b d e, b + 4 * d = M → (1 ≤ a + b ∨ d = 0) →
    (⟨a, b, 0, d, e⟩ : Q) [fm]⊢* ⟨a + b + 2 * d, 0, 0, 0, e + b + 4 * d⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M IH
  intro a b d e hM hpre
  rcases d with _ | d
  · simp only [Nat.mul_zero, Nat.add_zero]
    exact bChain b a e
  · rcases a with _ | a
    · -- a = 0, so b ≥ 1
      rcases b with _ | b
      · simp at hpre
      · step fm
        have h := IH (b + 4 * (d + 1)) (by omega) 1 b (d + 1) (e + 1) rfl (by omega)
        apply stepStar_trans h
        rw [show 1 + b + 2 * (d + 1) = 0 + (b + 1) + 2 * (d + 1) from by ring,
            show e + 1 + b + 4 * (d + 1) = e + (b + 1) + 4 * (d + 1) from by ring]
        finish
    · -- a ≥ 1
      step fm
      have h := IH ((b + 3) + 4 * d) (by omega) a (b + 3) d (e + 1) rfl (by omega)
      apply stepStar_trans h
      rw [show a + (b + 3) + 2 * d = (a + 1) + b + 2 * (d + 1) from by ring,
          show e + 1 + (b + 3) + 4 * d = e + b + 4 * (d + 1) from by ring]
      finish

/-- The canonical macro-round. -/
theorem macroStep (a e : ℕ) (he : 1 ≤ e) (ha : e + 3 ≤ 3 * a) :
    (⟨a, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨a + e + 2, 0, 0, 0, 4 * e + 5⟩ := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨ef, rfl⟩ : ∃ ef, e = ef + 1 := ⟨e - 1, by omega⟩
  -- phase 1
  apply stepStar_trans (phase1 (ef + 1) (a' + 1) 0)
  rw [Nat.zero_add]
  -- bridge: R5 then R1
  step fm
  step fm
  -- rounds: reduce c from ef down to its residue mod 3
  obtain ⟨k, s, hs, hk⟩ : ∃ k s, s < 3 ∧ ef = s + 3 * k :=
    ⟨ef / 3, ef % 3, by omega, by omega⟩
  obtain ⟨β, rfl⟩ : ∃ β, a' = β + k := ⟨a' - k, by omega⟩
  subst hk
  apply stepStar_trans (roundLem k β s 1 1)
  -- now at (β, 0, s, 2 + 2k, 1 + 4k); dispatch on residue s
  interval_cases s
  · -- s = 0
    have h := drainC0 (0 + 4 * (1 + 1 + 2 * k)) β 0 (1 + 1 + 2 * k) (1 + 4 * k) rfl
      (Or.inl (by omega))
    apply stepStar_trans h
    rw [show β + 0 + 2 * (1 + 1 + 2 * k) = β + k + 1 + (0 + 3 * k + 1) + 2 from by ring,
        show 1 + 4 * k + 0 + 4 * (1 + 1 + 2 * k) = 4 * (0 + 3 * k + 1) + 5 from by ring]
    finish
  · -- s = 1
    obtain ⟨β, rfl⟩ : ∃ β', β = β' + 1 := ⟨β - 1, by omega⟩
    rw [show (1 : ℕ) + 1 + 2 * k = 2 * k + 1 + 1 from by ring]
    step fm
    step fm
    have h := drainC0 (2 + 4 * (2 * k + 1 + 1)) β 2 (2 * k + 1 + 1) (1 + 4 * k + 1 + 1) rfl
      (Or.inl (by omega))
    apply stepStar_trans h
    rw [show β + 2 + 2 * (2 * k + 1 + 1) = β + 1 + k + 1 + (1 + 3 * k + 1) + 2 from by ring,
        show 1 + 4 * k + 1 + 1 + 2 + 4 * (2 * k + 1 + 1) = 4 * (1 + 3 * k + 1) + 5 from by ring]
    finish
  · -- s = 2
    obtain ⟨β, rfl⟩ : ∃ β', β = β' + 1 := ⟨β - 1, by omega⟩
    rw [show (1 : ℕ) + 1 + 2 * k = 2 * k + 1 + 1 from by ring]
    step fm
    step fm
    step fm
    have h := drainC0 (1 + 4 * (2 * k + 1 + 1 + 1)) β 1 (2 * k + 1 + 1 + 1)
      (1 + 4 * k + 1 + 1 + 1) rfl (Or.inl (by omega))
    apply stepStar_trans h
    rw [show β + 1 + 2 * (2 * k + 1 + 1 + 1) = β + 1 + k + 1 + (2 + 3 * k + 1) + 2 from by ring,
        show 1 + 4 * k + 1 + 1 + 1 + 1 + 4 * (2 * k + 1 + 1 + 1) = 4 * (2 + 3 * k + 1) + 5
          from by ring]
    finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨3, 0, 0, 0, 5⟩) (by unfold c₀; execute fm 6)
  apply progress_nonhalt (fun q => ∃ a e, q = (⟨a, 0, 0, 0, e⟩ : Q) ∧ 1 ≤ e ∧ e + 3 ≤ 3 * a)
  · rintro c ⟨a, e, rfl, he, ha⟩
    exact ⟨⟨a + e + 2, 0, 0, 0, 4 * e + 5⟩, ⟨a + e + 2, 4 * e + 5, rfl, by omega, by omega⟩,
      macroStep a e he ha⟩
  · exact ⟨3, 5, rfl, by omega, by omega⟩

end Sz23_694_unofficial_559
