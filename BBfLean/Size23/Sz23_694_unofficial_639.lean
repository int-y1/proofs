import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #639: [9/10, 77/2, 4/21, 5/7, 98/55]

Vector representation:
```
-1  2 -1  0  0
-1  0  0  1  1
 2 -1  0 -1  0
 0  0  1 -1  0
 1  0 -1  2 -1
```

This Fractran program doesn't halt. It is the priority swap of machine #619 (cluster
#340/#619): the two fractions `77/2` and `4/21` fire in swapped order, so the `a`-rule
now takes priority over the `b,d`-rule. The orbit runs through the same canonical states
`(0,B,D,0,E)` with `B` even, `D` odd and the counter satisfying `D ≤ 6E`, and each phase-1
macro is the identical base-3 odometer scaling `D` by roughly `4/3` (`D ↦ D + 2⌈D/6⌉`,
always landing on another odd value) — the eight opening steps of the odometer never touch
the swapped rules, so they port verbatim. The priority swap only changes the drain: once
`c = 0` the machine drains `b` into `d` via interleaved `4/21`/`77/2` rounds
(`(0,b,0,d,e) ⊢⁺ (0,b-1,0,d+1,e+2)`, so `e` grows by two per unit of `b`), then drains
`d` back into `c` (`(0,0,c,d,e) ⊢⁺ (0,0,c+1,d-1,e)`) to reach the next canonical
`(0,0,D',0,E')`. Because the `b`-drain lifts `E` by `2b`, the invariant `D ≤ 6E` is
recreated with huge slack at every canonical state, so `E` never runs out and the odometer's
`98/55` rule is always supplied with a positive `e`; the machine never reaches the only
halting shape. The proof uses `progress_nonhalt` over the union of the canonical/odometer
family and the two drain families, each closed under a short fixed-length macro.

Author: Claude (Opus 4.8)
Tokens used: 85639
-/

namespace Sz23_694_unofficial_639

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b, c, d+2, e⟩
  | _ => none

/-! ## Phase-1 odometer macros (one iteration = 8 steps, ports verbatim from #619) -/

/-- Phase-1 iteration, empty carry: `D ↦ D-6`, `B: 0 ↦ 8`, `E ↦ E-1`. -/
theorem iterA0 (k E : ℕ) : ((0,0,2*k+7,0,E+1):Q) [fm]⊢⁺ (0,8,2*k+1,0,E) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Phase-1 iteration, nonempty carry: `D ↦ D-6`, `B: b+2 ↦ b+10`, `E ↦ E-1`. -/
theorem iterApos (b k E : ℕ) : ((0,b+2,2*k+7,0,E+1):Q) [fm]⊢⁺ (0,b+10,2*k+1,0,E) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-! ## Phase-1 exit macros (`D ∈ {1,3,5}`) -/

theorem exitD1_B0 (E : ℕ) : ((0,0,1,0,E+1):Q) [fm]⊢⁺ (0,0,0,3,E+1) := by
  step fm; step fm; finish

theorem exitD1_Bpos (b E : ℕ) : ((0,b+2,1,0,E+1):Q) [fm]⊢⁺ (0,b+2,0,3,E+1) := by
  step fm; step fm; finish

theorem exitD3_B0 (E : ℕ) : ((0,0,3,0,E+1):Q) [fm]⊢⁺ (0,3,0,2,E+1) := by
  step fm; step fm; step fm; step fm; step fm; finish

theorem exitD3_Bpos (b E : ℕ) : ((0,b+2,3,0,E+1):Q) [fm]⊢⁺ (0,b+5,0,2,E+1) := by
  step fm; step fm; step fm; step fm; step fm; finish

theorem exitD5_B0 (E : ℕ) : ((0,0,5,0,E+1):Q) [fm]⊢⁺ (0,6,0,1,E+1) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

theorem exitD5_Bpos (b E : ℕ) : ((0,b+2,5,0,E+1):Q) [fm]⊢⁺ (0,b+8,0,1,E+1) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-! ## Drain rounds -/

/-- Phase-2 (`b`-drain) round: `b ↦ b-1`, `d ↦ d+1`, `e ↦ e+2`. -/
theorem f2round (b d e : ℕ) : ((0,b+1,0,d+1,e):Q) [fm]⊢⁺ (0,b,0,d+2,e+2) := by
  step fm; step fm; step fm; finish

/-- Phase-3 (`d`-drain) round: `d ↦ d-1`, `c ↦ c+1`. -/
theorem f4round (c d e : ℕ) : ((0,0,c,d+1,e):Q) [fm]⊢⁺ (0,0,c+1,d,e) := by
  step fm; finish

/-! ## Non-halting via a closed union of families -/

/-- The reachable region:
* F1: canonical / phase-1 loop `(0,B,D,0,E)` with `B` even, `D` odd, `1 ≤ D ≤ 6E`;
* F2: `b`-drain `(0,b,0,d,e)` with `b,d ≥ 1`, `b+d` odd, `d ≤ 6e+11b`;
* F4: `d`-drain `(0,0,c,d,e)` with `d ≥ 1`, `c+d` odd, `c+d ≤ 6e`. -/
def P : Q → Prop := fun q ↦
    (∃ B D E, q = ((0,B,D,0,E):Q) ∧ B % 2 = 0 ∧ D % 2 = 1 ∧ 1 ≤ D ∧ D ≤ 6*E)
  ∨ (∃ b d e, q = ((0,b,0,d,e):Q) ∧ (b+d) % 2 = 1 ∧ 1 ≤ b ∧ 1 ≤ d ∧ d ≤ 6*e+11*b)
  ∨ (∃ c d e, q = ((0,0,c,d,e):Q) ∧ (c+d) % 2 = 1 ∧ 1 ≤ d ∧ c+d ≤ 6*e)

theorem P_progress (q : Q) (hq : P q) : ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  rcases hq with ⟨B,D,E,rfl,hB,hD,hD1,hE⟩ | ⟨b,d,e,rfl,hbd,hb,hd,hi⟩ |
    ⟨c,d,e,rfl,hcd,hd,hi⟩
  · -- F1
    obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    have hDcase : D = 1 ∨ D = 3 ∨ D = 5 ∨ 7 ≤ D := by omega
    have hBcase : B = 0 ∨ ∃ b, B = b + 2 := by
      rcases Nat.eq_zero_or_pos B with h | h
      · exact Or.inl h
      · exact Or.inr ⟨B - 2, by omega⟩
    rcases hDcase with rfl | rfl | rfl | hD7
    · rcases hBcase with rfl | ⟨b, rfl⟩
      · exact ⟨_, Or.inr (Or.inr ⟨0,3,E+1, rfl, by omega, by omega, by omega⟩), exitD1_B0 E⟩
      · exact ⟨_, Or.inr (Or.inl ⟨b+2,3,E+1, rfl, by omega, by omega, by omega, by omega⟩),
          exitD1_Bpos b E⟩
    · rcases hBcase with rfl | ⟨b, rfl⟩
      · exact ⟨_, Or.inr (Or.inl ⟨3,2,E+1, rfl, by omega, by omega, by omega, by omega⟩),
          exitD3_B0 E⟩
      · exact ⟨_, Or.inr (Or.inl ⟨b+5,2,E+1, rfl, by omega, by omega, by omega, by omega⟩),
          exitD3_Bpos b E⟩
    · rcases hBcase with rfl | ⟨b, rfl⟩
      · exact ⟨_, Or.inr (Or.inl ⟨6,1,E+1, rfl, by omega, by omega, by omega, by omega⟩),
          exitD5_B0 E⟩
      · exact ⟨_, Or.inr (Or.inl ⟨b+8,1,E+1, rfl, by omega, by omega, by omega, by omega⟩),
          exitD5_Bpos b E⟩
    · obtain ⟨k, rfl⟩ : ∃ k, D = 2*k+7 := ⟨(D-7)/2, by omega⟩
      rcases hBcase with rfl | ⟨b, rfl⟩
      · exact ⟨_, Or.inl ⟨8, 2*k+1, E, rfl, by omega, by omega, by omega, by omega⟩,
          iterA0 k E⟩
      · exact ⟨_, Or.inl ⟨b+10, 2*k+1, E, rfl, by omega, by omega, by omega, by omega⟩,
          iterApos b k E⟩
  · -- F2
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb'
    · -- b becomes 0 → F4
      exact ⟨_, Or.inr (Or.inr ⟨0,d+2,e+2, rfl, by omega, by omega, by omega⟩), f2round 0 d e⟩
    · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      exact ⟨_, Or.inr (Or.inl ⟨b+1,d+2,e+2, rfl, by omega, by omega, by omega, by omega⟩),
        f2round (b+1) d e⟩
  · -- F4
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · -- d becomes 0 → F1
      exact ⟨_, Or.inl ⟨0, c+1, e, rfl, by omega, by omega, by omega, by omega⟩, f4round c 0 e⟩
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      exact ⟨_, Or.inr (Or.inr ⟨c+1,d+1,e, rfl, by omega, by omega, by omega⟩), f4round c (d+1) e⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,1,0,1)) (by execute fm 2)
  exact progress_nonhalt (fm := fm) P P_progress
    (Or.inl ⟨0, 1, 1, rfl, by omega, by omega, by omega, by omega⟩)

end Sz23_694_unofficial_639
