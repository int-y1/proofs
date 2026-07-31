import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #271: [35/18, 55/2, 8/77, 9/5, 7/3]

Vector representation:
```
-1 -2  1  1  0
-1  0  1  0  1
 3  0  0 -1 -1
 0  2 -1  0  0
 0 -1  0  1  0
```

This Fractran program doesn't halt.

The orbit closes on the widened canonical family `(0, β, c, 0, e)` with a carry
bit `β ∈ {0,1}`, which the seed reaches via `c₀ ⊢ (0,0,1,0,1)`. Each cycle loads
`c` into register `b` with an R4-chain (`b := β + 2c`), fires R5/R3 to seed the
processing register `a := 3`, then runs the core "engine": a b-drain built from
`R1,R1,R1,R3` super-rounds (`b -= 6`, peeling three at a time) followed by an
`R3,R2,R2,R2` d-drain. The engine sends `(3, 2m+r, 0, 0, e) ⊢* (0, r, 3m+3, 0,
e+m+3)`, giving the two clean macros `(0,0,c,0,e) ⊢⁺ (0,1,3c,0,e+c+1)` and
`(0,1,c,0,e) ⊢⁺ (0,0,3c+3,0,e+c+2)`. The linear invariant `c ≤ 3e` (resp.
`c ≤ 3e-1`) is preserved by both macros and keeps `e` large enough for every R3,
so the counter never runs out and the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 175337
-/

namespace Sz23_694_unofficial_271

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- R4-chain: moves register `c` into `b` (each R4 turns one `c` into two `b`). -/
theorem loadR4 : ∀ c b e, ((0, b, c, 0, e) : Q) [fm]⊢* ((0, b + 2*c, 0, 0, e) : Q) := by
  intro c
  induction' c with c ih <;> intro b e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (b+2) e); ring_nf; finish

/-- Three `R1` steps of a super-round: `b -= 6`, moving three units into `c` and `d`. -/
theorem threeR1 : ∀ B c d e, ((3, B + 6, c, d, e) : Q) [fm]⊢* ((0, B, c+3, d+3, e) : Q) := by
  intro B c d e; step fm; step fm; step fm; finish

/-- d-drain (carry bit `0`): `R3,R2,R2,R2` rounds empty `d` into `c`, growing `e`. -/
theorem drainB0 : ∀ D c e, ((0, 0, c, D, e+1) : Q) [fm]⊢* ((0, 0, c + 3*D, 0, e+1 + 2*D) : Q) := by
  intro D
  induction' D with D ih <;> intro c e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+3) (e+2)); ring_nf; finish

/-- d-drain (carry bit `1`): same rounds but the odd `b = 1` rides along untouched. -/
theorem drainB1 : ∀ D c e, ((0, 1, c, D, e+1) : Q) [fm]⊢* ((0, 1, c + 3*D, 0, e+1 + 2*D) : Q) := by
  intro D
  induction' D with D ih <;> intro c e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+3) (e+2)); ring_nf; finish

/-- Engine (carry bit `0`): `(3, 2m, c, d, e) ⊢* (0, 0, 3m+3+c+3d, 0, e+m+3+2d)`. -/
theorem engine0 : ∀ m c d e, m ≤ 3*e + 2 →
    ((3, 2*m, c, d, e) : Q) [fm]⊢* ((0, 0, 3*m+3+c+3*d, 0, e+m+3+2*d) : Q) := by
  intro m
  induction' m using Nat.strongRecOn with m ih
  intro c d e hle
  match m with
  | 0 =>
    step fm; step fm; step fm
    apply stepStar_trans (drainB0 d (c+3) (e+2)); ring_nf; finish
  | 1 =>
    step fm; step fm; step fm
    apply stepStar_trans (drainB0 (d+1) (c+3) (e+1)); ring_nf; finish
  | 2 =>
    step fm; step fm; step fm
    apply stepStar_trans (drainB0 (d+2) (c+3) e); ring_nf; finish
  | k+3 =>
    obtain ⟨e', rfl⟩ : ∃ e', e = e'+1 := ⟨e-1, by omega⟩
    have h1 := threeR1 (2*k) c d (e'+1)
    rw [show (2:ℕ)*k + 6 = 2*(k+3) from by ring] at h1
    apply stepStar_trans h1
    step fm
    apply stepStar_trans (ih k (by omega) (c+3) (d+2) e' (by omega))
    ring_nf; finish

/-- Engine (carry bit `1`): `(3, 2m+1, c, d, e) ⊢* (0, 1, 3m+3+c+3d, 0, e+m+3+2d)`. -/
theorem engine1 : ∀ m c d e, m ≤ 3*e + 2 →
    ((3, 2*m+1, c, d, e) : Q) [fm]⊢* ((0, 1, 3*m+3+c+3*d, 0, e+m+3+2*d) : Q) := by
  intro m
  induction' m using Nat.strongRecOn with m ih
  intro c d e hle
  match m with
  | 0 =>
    step fm; step fm; step fm
    apply stepStar_trans (drainB1 d (c+3) (e+2)); ring_nf; finish
  | 1 =>
    step fm; step fm; step fm
    apply stepStar_trans (drainB1 (d+1) (c+3) (e+1)); ring_nf; finish
  | 2 =>
    step fm; step fm; step fm
    apply stepStar_trans (drainB1 (d+2) (c+3) e); ring_nf; finish
  | k+3 =>
    obtain ⟨e', rfl⟩ : ∃ e', e = e'+1 := ⟨e-1, by omega⟩
    have h1 := threeR1 (2*k+1) c d (e'+1)
    rw [show (2:ℕ)*k+1 + 6 = 2*(k+3)+1 from by ring] at h1
    apply stepStar_trans h1
    step fm
    apply stepStar_trans (ih k (by omega) (c+3) (d+2) e' (by omega))
    ring_nf; finish

/-- Macro on carry bit `0`: `(0,0,c,0,e) ⊢⁺ (0,1,3c,0,e+c+1)`. -/
theorem macro0 : ∀ c e, 1 ≤ c → 1 ≤ e → c ≤ 3*e →
    ((0, 0, c, 0, e) : Q) [fm]⊢⁺ ((0, 1, 3*c, 0, e+c+1) : Q) := by
  intro c e hc he hce
  obtain ⟨c', rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e'+1 := ⟨e-1, by omega⟩
  have hL := loadR4 (c'+1) 0 (e'+1)
  rw [show (0:ℕ) + 2*(c'+1) = 2*c'+2 from by ring] at hL
  apply stepStar_stepPlus_stepPlus hL
  step fm; step fm
  apply stepStar_trans (engine1 c' 0 0 e' (by omega)); ring_nf; finish

/-- Macro on carry bit `1`: `(0,1,c,0,e) ⊢⁺ (0,0,3c+3,0,e+c+2)`. -/
theorem macro1 : ∀ c e, 1 ≤ c → 1 ≤ e → c ≤ 3*e - 1 →
    ((0, 1, c, 0, e) : Q) [fm]⊢⁺ ((0, 0, 3*c+3, 0, e+c+2) : Q) := by
  intro c e hc he hce
  obtain ⟨c', rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e'+1 := ⟨e-1, by omega⟩
  have hL := loadR4 (c'+1) 1 (e'+1)
  rw [show (1:ℕ) + 2*(c'+1) = 2*c'+3 from by ring] at hL
  apply stepStar_stepPlus_stepPlus hL
  step fm; step fm
  apply stepStar_trans (engine0 (c'+1) 0 0 e' (by omega)); ring_nf; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 1, 0, 1) : Q)) (by unfold c₀; step fm; finish)
  apply progress_nonhalt (fm := fm)
    (P := fun q => (∃ c e, q = ((0, 0, c, 0, e) : Q) ∧ 1 ≤ c ∧ 1 ≤ e ∧ c ≤ 3*e) ∨
                   (∃ c e, q = ((0, 1, c, 0, e) : Q) ∧ 1 ≤ c ∧ 1 ≤ e ∧ c ≤ 3*e - 1))
  · intro q hq
    rcases hq with ⟨c, e, rfl, hc, he, hce⟩ | ⟨c, e, rfl, hc, he, hce⟩
    · exact ⟨_, Or.inr ⟨3*c, e+c+1, rfl, by omega, by omega, by omega⟩, macro0 c e hc he hce⟩
    · exact ⟨_, Or.inl ⟨3*c+3, e+c+2, rfl, by omega, by omega, by omega⟩, macro1 c e hc he hce⟩
  · exact Or.inl ⟨1, 1, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_271
