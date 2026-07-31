import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #619: [9/10, 4/21, 77/2, 5/7, 98/55]

Vector representation:
```
-1  2 -1  0  0
 2 -1  0 -1  0
-1  0  0  1  1
 0  0  1 -1  0
 1  0 -1  2 -1
```

This Fractran program doesn't halt. It is the register relabeling of machine #340 that
swaps the two registers `c` and `d` (with the top two fractions in swapped priority),
so the orbit runs through the same canonical states `(0,0,D,0,E)` with `D` odd and the
counter `E` satisfying `6E ≥ D`; each macro is a base-3 odometer scaling `D` by roughly
`4/3` (`D ↦ D + 2⌈D/6⌉`, always landing on another odd value) while draining a register
through a chain of `R5`/`R2` rounds that build up `b`, then draining `b` into `a`, `a`
into `c`, and `c` back into `d`. Across canonical states the counter `E` only ever grows,
so it can never reach `0`; the invariant `6E ≥ D` (preserved by the phase-1 odometer)
keeps every `R5` supplied with a positive `e`, so the machine never reaches the only
halting shape. The priority swap changes the intermediate path inside the `b`-drain but
every canonical→canonical macro lands on the same next canonical state, so the proof uses
`progress_nonhalt` over the union of the canonical/phase-1 family and the three drain
families, each closed under a short fixed-length macro.

Author: Claude (Opus 4.8)
Tokens used: 71862
-/

namespace Sz23_694_unofficial_619

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b, c, d+2, e⟩
  | _ => none

/-! ## Phase-1 odometer macros (one iteration = 8 steps) -/

/-- Phase-1 iteration, empty carry: `D ↦ D-6`, `B: 0 ↦ 8`, `E ↦ E-1`. -/
theorem iterA0 (k E : ℕ) : ((0,0,2*k+7,0,E+1):Q) [fm]⊢⁺ (0,8,2*k+1,0,E) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Phase-1 iteration, nonempty carry: `D ↦ D-6`, `B: b+2 ↦ b+10`, `E ↦ E-1`. -/
theorem iterApos (b k E : ℕ) : ((0,b+2,2*k+7,0,E+1):Q) [fm]⊢⁺ (0,b+10,2*k+1,0,E) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-! ## Phase-1 exit macros (`D ∈ {1,3,5}`) -/

theorem exitD1_B0 (E : ℕ) : ((0,0,1,0,E+1):Q) [fm]⊢⁺ (0,0,0,3,E+1) := by
  step fm; step fm; finish

theorem exitD1_Bpos (b E : ℕ) : ((0,b+2,1,0,E+1):Q) [fm]⊢⁺ (5,b,0,0,E) := by
  step fm; step fm; step fm; finish

theorem exitD3_B0 (E : ℕ) : ((0,0,3,0,E+1):Q) [fm]⊢⁺ (3,2,0,0,E) := by
  step fm; step fm; step fm; step fm; step fm; finish

theorem exitD3_Bpos (b E : ℕ) : ((0,b+2,3,0,E+1):Q) [fm]⊢⁺ (3,b+4,0,0,E) := by
  step fm; step fm; step fm; step fm; step fm; finish

theorem exitD5_B0 (E : ℕ) : ((0,0,5,0,E+1):Q) [fm]⊢⁺ (1,6,0,0,E) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

theorem exitD5_Bpos (b E : ℕ) : ((0,b+2,5,0,E+1):Q) [fm]⊢⁺ (1,b+8,0,0,E) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-! ## Drain rounds -/

/-- Phase-2 (`b`-drain) round: `(a+1,b+1) ↦ (a+2,b)`, `e ↦ e+1`. -/
theorem f2round (a b e : ℕ) : ((a+1,b+1,0,0,e):Q) [fm]⊢⁺ (a+2,b,0,0,e+1) := by
  step fm; step fm; finish

/-- Phase-2 with empty `b`: transfer to a `d`-carrying shape. -/
theorem f2b0 (a e : ℕ) : ((a+1,0,0,0,e):Q) [fm]⊢⁺ (a,0,0,1,e+1) := by
  step fm; finish

/-- Phase-3 (`a`-drain) round: `a ↦ a-1`, `d ↦ d+1`, `e ↦ e+1`. -/
theorem f3round (a c e : ℕ) : ((a+1,0,0,c,e):Q) [fm]⊢⁺ (a,0,0,c+1,e+1) := by
  step fm; finish

/-- Phase-4 (`d`-drain) round: `d ↦ d-1`, `c ↦ c+1`. -/
theorem f4round (c d e : ℕ) : ((0,0,d,c+1,e):Q) [fm]⊢⁺ (0,0,d+1,c,e) := by
  step fm; finish

/-! ## Non-halting via a closed union of families -/

/-- The reachable region (registers `c` and `d` swapped relative to #340):
* F1: canonical / phase-1 loop `(0,B,D,0,E)` with `B` even, `D` odd, `6E ≥ D`;
* F2: `b`-drain `(a,b,0,0,e)` with `a ≥ 1`, `a+b` odd;
* F3: `a`-drain `(a,0,0,c,e)` with `a ≥ 1`, `a+c` odd, `c ≤ 6e+5a`;
* F4: `d`-drain `(0,0,d,c,e)` with `c ≥ 1`, `c+d` odd, `c+d ≤ 6e`. -/
def P : Q → Prop := fun q ↦
    (∃ B D E, q = ((0,B,D,0,E):Q) ∧ B % 2 = 0 ∧ D % 2 = 1 ∧ 1 ≤ D ∧ D ≤ 6*E)
  ∨ (∃ a b e, q = ((a,b,0,0,e):Q) ∧ 1 ≤ a ∧ (a+b) % 2 = 1)
  ∨ (∃ a c e, q = ((a,0,0,c,e):Q) ∧ 1 ≤ a ∧ (a+c) % 2 = 1 ∧ c ≤ 6*e+5*a)
  ∨ (∃ c d e, q = ((0,0,d,c,e):Q) ∧ 1 ≤ c ∧ (c+d) % 2 = 1 ∧ c+d ≤ 6*e)

theorem P_progress (q : Q) (hq : P q) : ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  rcases hq with ⟨B,D,E,rfl,hB,hD,hD1,hE⟩ | ⟨a,b,e,rfl,ha,hab⟩ |
    ⟨a,c,e,rfl,ha,hac,hc6⟩ | ⟨c,d,e,rfl,hc,hcd,hcd6⟩
  · -- F1
    obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    have hDcase : D = 1 ∨ D = 3 ∨ D = 5 ∨ 7 ≤ D := by omega
    have hBcase : B = 0 ∨ ∃ b, B = b + 2 := by
      rcases Nat.eq_zero_or_pos B with h | h
      · exact Or.inl h
      · exact Or.inr ⟨B - 2, by omega⟩
    rcases hDcase with rfl | rfl | rfl | hD7
    · rcases hBcase with rfl | ⟨b, rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨3,0,E+1, rfl, by omega, by omega, by omega⟩)),
          exitD1_B0 E⟩
      · exact ⟨_, Or.inr (Or.inl ⟨5,b,E, rfl, by omega, by omega⟩), exitD1_Bpos b E⟩
    · rcases hBcase with rfl | ⟨b, rfl⟩
      · exact ⟨_, Or.inr (Or.inl ⟨3,2,E, rfl, by omega, by omega⟩), exitD3_B0 E⟩
      · exact ⟨_, Or.inr (Or.inl ⟨3,b+4,E, rfl, by omega, by omega⟩), exitD3_Bpos b E⟩
    · rcases hBcase with rfl | ⟨b, rfl⟩
      · exact ⟨_, Or.inr (Or.inl ⟨1,6,E, rfl, by omega, by omega⟩), exitD5_B0 E⟩
      · exact ⟨_, Or.inr (Or.inl ⟨1,b+8,E, rfl, by omega, by omega⟩), exitD5_Bpos b E⟩
    · obtain ⟨k, rfl⟩ : ∃ k, D = 2*k+7 := ⟨(D-7)/2, by omega⟩
      rcases hBcase with rfl | ⟨b, rfl⟩
      · exact ⟨_, Or.inl ⟨8, 2*k+1, E, rfl, by omega, by omega, by omega, by omega⟩,
          iterA0 k E⟩
      · exact ⟨_, Or.inl ⟨b+10, 2*k+1, E, rfl, by omega, by omega, by omega, by omega⟩,
          iterApos b k E⟩
  · -- F2
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · -- b = 0, state (a+1,0,0,0,e)
      rcases Nat.eq_zero_or_pos a with rfl | ha'
      · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨1,0,e+1, rfl, by omega, by omega, by omega⟩)),
          f2b0 0 e⟩
      · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        exact ⟨_, Or.inr (Or.inr (Or.inl ⟨a+1,1,e+1, rfl, by omega, by omega, by omega⟩)),
          f2b0 (a+1) e⟩
    · -- b ≥ 1
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      exact ⟨_, Or.inr (Or.inl ⟨a+2,b,e+1, rfl, by omega, by omega⟩), f2round a b e⟩
  · -- F3
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha'
    · -- a becomes 0 → F4
      exact ⟨_, Or.inr (Or.inr (Or.inr ⟨c+1,0,e+1, rfl, by omega, by omega, by omega⟩)),
        f3round 0 c e⟩
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      exact ⟨_, Or.inr (Or.inr (Or.inl ⟨a+1,c+1,e+1, rfl, by omega, by omega, by omega⟩)),
        f3round (a+1) c e⟩
  · -- F4
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc'
    · -- c becomes 0 → F1
      exact ⟨_, Or.inl ⟨0, d+1, e, rfl, by omega, by omega, by omega, by omega⟩, f4round 0 d e⟩
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      exact ⟨_, Or.inr (Or.inr (Or.inr ⟨c+1,d+1,e, rfl, by omega, by omega, by omega⟩)),
        f4round (c+1) d e⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,1,0,1)) (by execute fm 2)
  exact progress_nonhalt (fm := fm) P P_progress
    (Or.inl ⟨0, 1, 1, rfl, by omega, by omega, by omega, by omega⟩)

end Sz23_694_unofficial_619
