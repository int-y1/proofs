import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #449: [63/10, 4/33, 847/2, 25/7, 2/11]

Vector representation:
```
-1  2 -1  1  0
 2 -1  0  0 -1
-1  0  0  1  2
 0  0  2 -1  0
 1  0  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, d, e)` (registers
`a`, `b`, `c` empty). On this pair the machine advances by a clean affine map
`d ↦ 8·d + 1`, `e ↦ e + 8·d + 1`, so both registers grow without bound and the machine
runs forever. Each macro-step decomposes into: an `R4` chain draining `d` into `c`
(`c = 2d`), an `R5` opener, an interleaved `R1/R2` "dance" that consumes `c` while `b`
grows (the `a` register oscillates `2 → 0 → 2`), and a combined `R2/R3` drain of the
remaining `(a, b)` back into `(d, e)`. Writing `d = D + 1` and `e = D + H + 2` with
`(D, H) ∈ ℕ²` the whole family is deterministic: `(D, H) ↦ (8D+8, D+H+1)`, covering
every reachable canonical state, so `progress_nonhalt_simple` closes it.

Author: Claude
Tokens used: 123414
-/

namespace Sz23_694_unofficial_449

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas (each fires the indicated match arm). -/

theorem sR1 : ∀ a b c d e, ((a+1, b, c+1, d, e) : Q) [fm]⊢ (a, b+2, c, d+1, e) :=
  fun _ _ _ _ _ => rfl
theorem sR2 : ∀ a b d e, ((a, b+1, 0, d, e+1) : Q) [fm]⊢ (a+2, b, 0, d, e) := by
  intro a b d e; rcases a with _ | a <;> rfl
theorem sR2c : ∀ b c d e, ((0, b+1, c, d, e+1) : Q) [fm]⊢ (2, b, c, d, e) :=
  fun _ _ _ _ => rfl
theorem sR3b0 : ∀ a d e, ((a+1, 0, 0, d, e) : Q) [fm]⊢ (a, 0, 0, d+1, e+2) := by
  intro a d e; rcases e with _ | e <;> rfl
theorem sR3e0 : ∀ a b d, ((a+1, b, 0, d, 0) : Q) [fm]⊢ (a, b, 0, d+1, 2) := by
  intro a b d; rcases b with _ | b <;> rfl
theorem sR4 : ∀ c d e, ((0, 0, c, d+1, e) : Q) [fm]⊢ (0, 0, c+2, d, e) :=
  fun _ _ _ => rfl
theorem sR5 : ∀ c e, ((0, 0, c, 0, e+1) : Q) [fm]⊢ (1, 0, c, 0, e) :=
  fun _ _ => rfl

/-! ## Phase lemmas. -/

/-- `R4` chain: with `a = b = 0`, every unit of `d` moves two units into `c`. -/
theorem phaseR4 : ∀ k c e, ((0, 0, c, k, e) : Q) [fm]⊢* (0, 0, c + 2 * k, 0, e) := by
  intro k
  induction k with
  | zero => intro c e; rw [show c + 2 * 0 = c from by ring]; finish
  | succ k ih =>
    intro c e
    apply stepStar_trans (step_stepStar (sR4 c k e))
    apply stepStar_trans (ih (c + 2) e)
    rw [show (c + 2) + 2 * k = c + 2 * (k + 1) from by ring]; finish

/-- The `R1/R2` dance: with `c = 2k+1` remaining, each `(R1,R1,R2)` block consumes two
of `c` and one of `e`, growing `b` by three and `d` by two; a final `R1` clears `c`. -/
theorem phaseDance : ∀ k B D E,
    ((2, B, 2 * k + 1, D, k + E) : Q) [fm]⊢* (1, B + 3 * k + 2, 0, D + 2 * k + 1, E) := by
  intro k
  induction k with
  | zero =>
    intro B D E
    rw [show 2 * 0 + 1 = 1 from by ring, show 0 + E = E from by ring,
        show B + 3 * 0 + 2 = B + 2 from by ring, show D + 2 * 0 + 1 = D + 1 from by ring]
    exact step_stepStar (sR1 1 B 0 D E)
  | succ k ih =>
    intro B D E
    rw [show 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 from by ring,
        show (k + 1) + E = (k + E) + 1 from by ring]
    apply stepStar_trans (step_stepStar (sR1 1 B ((2 * k + 1) + 1) D ((k + E) + 1)))
    apply stepStar_trans (step_stepStar (sR1 0 (B + 2) (2 * k + 1) (D + 1) ((k + E) + 1)))
    apply stepStar_trans (step_stepStar (sR2c (B + 3) (2 * k + 1) (D + 2) (k + E)))
    rw [show B + 3 * (k + 1) + 2 = (B + 3) + 3 * k + 2 from by ring,
        show D + 2 * (k + 1) + 1 = (D + 2) + 2 * k + 1 from by ring]
    exact ih (B + 3) (D + 2) E

/-- Combined `R2/R3` drain: from `(A, B, 0, D, E)` the machine empties `a` and `b` back
into `d` and `e`, firing `B` copies of `R2` and `A + 2B` copies of `R3`. -/
theorem drain : ∀ M A B D E, 3 * B + A ≤ M → (1 ≤ A ∨ 1 ≤ E ∨ B = 0) →
    ((A, B, 0, D, E) : Q) [fm]⊢* (0, 0, 0, D + A + 2 * B, E + 2 * A + 3 * B) := by
  intro M
  induction M with
  | zero =>
    intro A B D E hM _
    obtain ⟨rfl, rfl⟩ : A = 0 ∧ B = 0 := ⟨by omega, by omega⟩
    rw [show D + 0 + 2 * 0 = D from by ring, show E + 2 * 0 + 3 * 0 = E from by ring]; finish
  | succ M ih =>
    intro A B D E hM hinv
    rcases Nat.eq_zero_or_pos B with hB | hB
    · subst hB
      rcases Nat.eq_zero_or_pos A with hA | hA
      · subst hA
        rw [show D + 0 + 2 * 0 = D from by ring, show E + 2 * 0 + 3 * 0 = E from by ring]; finish
      · obtain ⟨A', rfl⟩ : ∃ x, A = x + 1 := ⟨A - 1, by omega⟩
        apply stepStar_trans (step_stepStar (sR3b0 A' D E))
        rw [show D + (A' + 1) + 2 * 0 = (D + 1) + A' + 2 * 0 from by ring,
            show E + 2 * (A' + 1) + 3 * 0 = (E + 2) + 2 * A' + 3 * 0 from by ring]
        exact ih A' 0 (D + 1) (E + 2) (by omega) (Or.inr (Or.inr rfl))
    · rcases Nat.eq_zero_or_pos E with hE | hE
      · subst hE
        have hA : 1 ≤ A := by rcases hinv with h | h | h <;> omega
        obtain ⟨A', rfl⟩ : ∃ x, A = x + 1 := ⟨A - 1, by omega⟩
        obtain ⟨B', rfl⟩ : ∃ x, B = x + 1 := ⟨B - 1, by omega⟩
        apply stepStar_trans (step_stepStar (sR3e0 A' (B' + 1) D))
        rw [show D + (A' + 1) + 2 * (B' + 1) = (D + 1) + A' + 2 * (B' + 1) from by ring,
            show (0 : ℕ) + 2 * (A' + 1) + 3 * (B' + 1) = 2 + 2 * A' + 3 * (B' + 1) from by ring]
        exact ih A' (B' + 1) (D + 1) 2 (by omega) (Or.inr (Or.inl (by omega)))
      · obtain ⟨B', rfl⟩ : ∃ x, B = x + 1 := ⟨B - 1, by omega⟩
        obtain ⟨E', rfl⟩ : ∃ x, E = x + 1 := ⟨E - 1, by omega⟩
        apply stepStar_trans (step_stepStar (sR2 A B' D E'))
        rw [show D + A + 2 * (B' + 1) = D + (A + 2) + 2 * B' from by ring,
            show (E' + 1) + 2 * A + 3 * (B' + 1) = E' + 2 * (A + 2) + 3 * B' from by ring]
        exact ih (A + 2) B' D E' (by omega) (Or.inl (by omega))

/-! ## Canonical macro. -/

/-- Canonical advance: `(0,0,0,D+1,D+H+2) ⊢* (0,0,0,8D+9,9D+H+11)`, written in the
`(D, H)` canonical form of the target. -/
theorem macroStar (D H : ℕ) :
    ((0, 0, 0, D + 1, D + H + 2) : Q) [fm]⊢*
      (0, 0, 0, (8 * D + 8) + 1, (8 * D + 8) + (D + H + 1) + 2) := by
  apply stepStar_trans (phaseR4 (D + 1) 0 (D + H + 2))
  rw [show (0 : ℕ) + 2 * (D + 1) = 2 * D + 2 from by ring]
  apply stepStar_trans (step_stepStar (sR5 (2 * D + 2) (D + H + 1)))
  apply stepStar_trans (step_stepStar (sR1 0 0 (2 * D + 1) 0 (D + H + 1)))
  apply stepStar_trans (step_stepStar (sR2c 1 (2 * D + 1) 1 (D + H)))
  apply stepStar_trans (phaseDance D 1 1 H)
  rw [show 1 + 3 * D + 2 = 3 * D + 3 from by ring, show 1 + 2 * D + 1 = 2 * D + 2 from by ring,
      show ((8 * D + 8) + 1 : ℕ) = (2 * D + 2) + 1 + 2 * (3 * D + 3) from by ring,
      show ((8 * D + 8) + (D + H + 1) + 2 : ℕ) = H + 2 * 1 + 3 * (3 * D + 3) from by ring]
  exact drain (3 * (3 * D + 3) + 1) 1 (3 * D + 3) (2 * D + 2) H (le_refl _) (Or.inl (by omega))

theorem macroPlus (D H : ℕ) :
    ((0, 0, 0, D + 1, D + H + 2) : Q) [fm]⊢⁺
      (0, 0, 0, (8 * D + 8) + 1, (8 * D + 8) + (D + H + 1) + 2) :=
  stepStar_stepPlus (macroStar D H) (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 0, 1, 2) : Q)) (by execute fm 1)
  refine progress_nonhalt_simple (fun p : ℕ × ℕ => ((0, 0, 0, p.1 + 1, p.1 + p.2 + 2) : Q))
    (0, 0) ?_
  rintro ⟨D, H⟩
  exact ⟨(8 * D + 8, D + H + 1), macroPlus D H⟩

end Sz23_694_unofficial_449
