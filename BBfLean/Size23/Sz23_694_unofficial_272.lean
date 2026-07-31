import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #272: [35/18, 8/55, 77/2, 9/7, 5/3]

Vector representation:
```
-1 -2  1  1  0
 3  0 -1  0 -1
-1  0  0  1  1
 0  2  0 -1  0
 0 -1  1  0  0
```

This Fractran program doesn't halt.

This machine is the register-relabeling (`c ↔ d`) of the already-proven holdout
#271 with two rule priorities swapped, so although the micro-trajectory differs the
same canonical family and macros survive. The orbit closes on the widened canonical
family `(0, β, 0, D, e)` with a carry bit `β ∈ {0,1}` and size register `D`, reached
from the seed by `c₀ ⊢ (0,0,0,1,1)`. Each cycle loads `D` into `b` with a B4-chain
(`b := β + 2D`), fires B5/B2 to seed the processing register `a := 3`, then runs an
"engine" of interleaved super-rounds: `B1,B1,B1,B2` rounds peel `b` by six while
growing `c`/`d`, and a final interleaved `B2`/`B3` drain empties `c` into `a` and `a`
into `d`/`e`. The engine sends `(3, b, c, d, E) ⊢* (0, b%2, 0, 3⌊b/2⌋+3+d+3c,
E+3+⌊b/2⌋+2c)`, giving the two clean macros `(0,0,0,D,e) ⊢⁺ (0,1,0,3D,e+D+1)` and
`(0,1,0,D,e) ⊢⁺ (0,0,0,3D+3,e+D+2)`. The linear invariant `D ≤ 3e` (resp.
`D ≤ 3e-1`) is preserved by both macros and keeps `e` large enough for every B2, so
the counter never runs out and the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 128396
-/

namespace Sz23_694_unofficial_272

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- B4-chain: moves register `d` into `b` (each B4 turns one `d` into two `b`). -/
theorem loadB4 : ∀ D b e, ((0, b, 0, D, e) : Q) [fm]⊢* ((0, b + 2*D, 0, 0, e) : Q) := by
  intro D
  induction' D with D ih <;> intro b e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (b+2) e); ring_nf; finish

/-- One super-round `B1,B1,B1,B2`: `b -= 6`, `c += 2`, `d += 3`, `e -= 1`. -/
theorem roundStep : ∀ B c d E, ((3, B+6, c, d, E+1) : Q) [fm]⊢* ((3, B, c+2, d+3, E) : Q) := by
  intro B c d E; step fm; step fm; step fm; step fm; finish

/-- Interleaved `B2`/`B3` drain (carry `0`): empties `c` into `a`, then `a` into
`d`/`e`. Uses the conserved bound `a + E ≥ 1` (never stuck). -/
theorem drainD0 : ∀ N a C d E, a + 4*C = N → 1 ≤ a + E →
    ((a, 0, C, d, E) : Q) [fm]⊢* ((0, 0, 0, d + a + 3*C, E + a + 2*C) : Q) := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a C d E hN hae
  match C, E with
  | 0, E =>
    match a with
    | 0 => simp only [Nat.mul_zero, Nat.add_zero]; finish
    | a'+1 =>
      step fm
      apply stepStar_trans (ih a' (by omega) a' 0 (d+1) (E+1) (by omega) (by omega))
      ring_nf; finish
  | C'+1, 0 =>
    match a with
    | 0 => exfalso; omega
    | a'+1 =>
      step fm
      apply stepStar_trans (ih (a' + 4*(C'+1)) (by omega) a' (C'+1) (d+1) 1 (by omega) (by omega))
      ring_nf; finish
  | C'+1, E'+1 =>
    step fm
    apply stepStar_trans (ih ((a+3) + 4*C') (by omega) (a+3) C' d E' (by omega) (by omega))
    ring_nf; finish

/-- Interleaved `B2`/`B3` drain (carry `1`): same, with the odd `b = 1` riding along. -/
theorem drainD1 : ∀ N a C d E, a + 4*C = N → 1 ≤ a + E →
    ((a, 1, C, d, E) : Q) [fm]⊢* ((0, 1, 0, d + a + 3*C, E + a + 2*C) : Q) := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a C d E hN hae
  match C, E with
  | 0, E =>
    match a with
    | 0 => simp only [Nat.mul_zero, Nat.add_zero]; finish
    | a'+1 =>
      step fm
      apply stepStar_trans (ih a' (by omega) a' 0 (d+1) (E+1) (by omega) (by omega))
      ring_nf; finish
  | C'+1, 0 =>
    match a with
    | 0 => exfalso; omega
    | a'+1 =>
      step fm
      apply stepStar_trans (ih (a' + 4*(C'+1)) (by omega) a' (C'+1) (d+1) 1 (by omega) (by omega))
      ring_nf; finish
  | C'+1, E'+1 =>
    step fm
    apply stepStar_trans (ih ((a+3) + 4*C') (by omega) (a+3) C' d E' (by omega) (by omega))
    ring_nf; finish

/-- Engine (final carry bit `0`, even `b = 2m`):
`(3, 2m, c, d, E) ⊢* (0, 0, 0, 3m+3+d+3c, E+3+m+2c)`. -/
theorem engine0 : ∀ m c d E, m ≤ 3*E + 2 →
    ((3, 2*m, c, d, E) : Q) [fm]⊢* ((0, 0, 0, 3*m+3+d+3*c, E+3+m+2*c) : Q) := by
  intro m
  induction' m using Nat.strongRecOn with m ih
  intro c d E hle
  match m with
  | 0 =>
    apply stepStar_trans (drainD0 (3 + 4*c) 3 c d E (by ring) (by omega)); ring_nf; finish
  | 1 =>
    step fm
    apply stepStar_trans (drainD0 (2 + 4*(c+1)) 2 (c+1) (d+1) E (by ring) (by omega)); ring_nf; finish
  | 2 =>
    step fm; step fm
    apply stepStar_trans (drainD0 (1 + 4*(c+2)) 1 (c+2) (d+2) E (by ring) (by omega)); ring_nf; finish
  | k+3 =>
    obtain ⟨E', rfl⟩ : ∃ E', E = E'+1 := ⟨E-1, by omega⟩
    have h1 := roundStep (2*k) c d E'
    rw [show (2:ℕ)*k + 6 = 2*(k+3) from by ring] at h1
    apply stepStar_trans h1
    apply stepStar_trans (ih k (by omega) (c+2) (d+3) E' (by omega))
    ring_nf; finish

/-- Engine (final carry bit `1`, odd `b = 2m+1`):
`(3, 2m+1, c, d, E) ⊢* (0, 1, 0, 3m+3+d+3c, E+3+m+2c)`. -/
theorem engine1 : ∀ m c d E, m ≤ 3*E + 2 →
    ((3, 2*m+1, c, d, E) : Q) [fm]⊢* ((0, 1, 0, 3*m+3+d+3*c, E+3+m+2*c) : Q) := by
  intro m
  induction' m using Nat.strongRecOn with m ih
  intro c d E hle
  match m with
  | 0 =>
    apply stepStar_trans (drainD1 (3 + 4*c) 3 c d E (by ring) (by omega)); ring_nf; finish
  | 1 =>
    step fm
    apply stepStar_trans (drainD1 (2 + 4*(c+1)) 2 (c+1) (d+1) E (by ring) (by omega)); ring_nf; finish
  | 2 =>
    step fm; step fm
    apply stepStar_trans (drainD1 (1 + 4*(c+2)) 1 (c+2) (d+2) E (by ring) (by omega)); ring_nf; finish
  | k+3 =>
    obtain ⟨E', rfl⟩ : ∃ E', E = E'+1 := ⟨E-1, by omega⟩
    have h1 := roundStep (2*k+1) c d E'
    rw [show (2:ℕ)*k+1 + 6 = 2*(k+3)+1 from by ring] at h1
    apply stepStar_trans h1
    apply stepStar_trans (ih k (by omega) (c+2) (d+3) E' (by omega))
    ring_nf; finish

/-- Macro on carry bit `0`: `(0,0,0,D,e) ⊢⁺ (0,1,0,3D,e+D+1)`. -/
theorem macro0 : ∀ D e, 1 ≤ D → 1 ≤ e → D ≤ 3*e →
    ((0, 0, 0, D, e) : Q) [fm]⊢⁺ ((0, 1, 0, 3*D, e+D+1) : Q) := by
  intro D e hD he hDe
  obtain ⟨D', rfl⟩ : ∃ D', D = D'+1 := ⟨D-1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e'+1 := ⟨e-1, by omega⟩
  have hL := loadB4 (D'+1) 0 (e'+1)
  rw [show (0:ℕ) + 2*(D'+1) = 2*D'+2 from by ring] at hL
  apply stepStar_stepPlus_stepPlus hL
  step fm; step fm
  apply stepStar_trans (engine1 D' 0 0 e' (by omega)); ring_nf; finish

/-- Macro on carry bit `1`: `(0,1,0,D,e) ⊢⁺ (0,0,0,3D+3,e+D+2)`. -/
theorem macro1 : ∀ D e, 1 ≤ D → 1 ≤ e → D ≤ 3*e - 1 →
    ((0, 1, 0, D, e) : Q) [fm]⊢⁺ ((0, 0, 0, 3*D+3, e+D+2) : Q) := by
  intro D e hD he hDe
  obtain ⟨D', rfl⟩ : ∃ D', D = D'+1 := ⟨D-1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e'+1 := ⟨e-1, by omega⟩
  have hL := loadB4 (D'+1) 1 (e'+1)
  rw [show (1:ℕ) + 2*(D'+1) = 2*(D'+1)+1 from by ring] at hL
  apply stepStar_stepPlus_stepPlus hL
  step fm; step fm
  apply stepStar_trans (engine0 (D'+1) 0 0 e' (by omega)); ring_nf; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 0, 1, 1) : Q)) (by unfold c₀; step fm; finish)
  apply progress_nonhalt (fm := fm)
    (P := fun q => (∃ D e, q = ((0, 0, 0, D, e) : Q) ∧ 1 ≤ D ∧ 1 ≤ e ∧ D ≤ 3*e) ∨
                   (∃ D e, q = ((0, 1, 0, D, e) : Q) ∧ 1 ≤ D ∧ 1 ≤ e ∧ D ≤ 3*e - 1))
  · intro q hq
    rcases hq with ⟨D, e, rfl, hD, he, hDe⟩ | ⟨D, e, rfl, hD, he, hDe⟩
    · exact ⟨_, Or.inr ⟨3*D, e+D+1, rfl, by omega, by omega, by omega⟩, macro0 D e hD he hDe⟩
    · exact ⟨_, Or.inl ⟨3*D+3, e+D+2, rfl, by omega, by omega, by omega⟩, macro1 D e hD he hDe⟩
  · exact Or.inl ⟨1, 1, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_272
