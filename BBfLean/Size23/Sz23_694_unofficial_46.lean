import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #46: [1/18, 35/2, 4/55, 3/25, 11/7, 2/11]

Vector representation:
```
-1 -2  0  0  0
-1  0  1  1  0
 2  0 -1  0 -1
 0  1 -2  0  0
 0  0  0 -1  1
 1  0  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family of "peaks" `(0, B, 0, D, 0)`
(only registers `b` and `d` populated) subject to the invariant `2*B ≤ D` and
`20 ≤ D`. Each canonical macro-step `(0,B,0,D,0) ⊢⁺ (0,B',0,D',0)` proceeds as:

* drain `d` into `e` (`drain`), reaching `(0,B,0,0,D)`;
* reduce `b` using the `R6,R1` pair `⌊B/2⌋` times (`reduce`), reaching
  `(0,r,0,0,E)` with `r = B mod 2` and `E = D - ⌊B/2⌋`;
* rebuild via the `R3,R2,R2` engine (`build`/`rounds`), reaching
  `(0,r,E,2E-1,0)`;
* convert `c` back into `b` with `R4` (`r4chain`); when `E` is odd a short
  `R5,R3,R1,R1` tail (`tail`) removes the leftover unit of `c`.

On this family the advance is `D' = 2E-1` (E even) or `D' = 2E-2` (E odd), with
`E ≥ 3D/4`, so `D' ≥ 3D/2 - 1 > D`: the register `d` grows without bound and the
machine runs forever. The invariant is preserved at every step (`advance`), and
`macroEven`/`macroOdd` cover both parities of `E`, so every canonical state the
orbit reaches has a proven canonical→canonical transition.

Author: Claude Opus 4.8
Tokens used: 142014
-/

namespace Sz23_694_unofficial_46

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+2, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Drain `d` fully into `e` via repeated `R5`. -/
theorem drain : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, D + e⟩ := by
  intro D; induction D with
  | zero => intro b e; simp only [Nat.zero_add]; finish
  | succ D ih =>
    intro b e
    step fm
    apply stepStar_trans (ih b (e + 1))
    rw [show (D + 1) + e = D + (e + 1) from by ring]; finish

/-- Reduce `b` via `R6,R1` pairs: each pair removes two from `b` and one from `e`. -/
theorem reduce : ∀ K r m, (⟨0, 2 * K + r, 0, 0, K + m⟩ : Q) [fm]⊢* ⟨0, r, 0, 0, m⟩ := by
  intro K; induction K with
  | zero => intro r m; simp only [Nat.mul_zero, Nat.zero_add]; finish
  | succ K ih =>
    intro r m
    rw [show 2 * (K + 1) + r = 2 * K + r + 2 from by ring,
      show (K + 1) + m = K + m + 1 from by ring]
    step fm; step fm
    exact ih r m

/-- The `R3,R2,R2` engine round, iterated: each round adds one to `c`, two to `d`,
and removes one from `e`. Requires `b ≤ 1` so that `R2` (not `R1`) fires. -/
theorem rounds : ∀ b, b ≤ 1 → ∀ n c d,
    (⟨0, b, c + 1, d, n⟩ : Q) [fm]⊢* ⟨0, b, c + 1 + n, d + 2 * n, 0⟩ := by
  intro b hb; interval_cases b
  · intro n; induction n with
    | zero => intro c d; simp only [Nat.add_zero, Nat.mul_zero]; finish
    | succ n ih =>
      intro c d
      step fm; step fm; step fm
      apply stepStar_trans (ih (c + 1) (d + 2))
      rw [show c + 1 + (n + 1) = c + 1 + 1 + n from by ring,
        show d + 2 * (n + 1) = d + 2 + 2 * n from by ring]; finish
  · intro n; induction n with
    | zero => intro c d; simp only [Nat.add_zero, Nat.mul_zero]; finish
    | succ n ih =>
      intro c d
      step fm; step fm; step fm
      apply stepStar_trans (ih (c + 1) (d + 2))
      rw [show c + 1 + (n + 1) = c + 1 + 1 + n from by ring,
        show d + 2 * (n + 1) = d + 2 + 2 * n from by ring]; finish

/-- Rebuild phase: from `(0,b,0,0,e)` (with `e ≥ 1`, `b ≤ 1`) reach
`(0,b,e,2e-1,0)`. -/
theorem build : ∀ b, b ≤ 1 → ∀ e, 1 ≤ e →
    (⟨0, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b, e, 2 * e - 1, 0⟩ := by
  intro b hb e he
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  interval_cases b
  · step fm; step fm
    apply stepStar_trans (rounds 0 (by omega) n 0 1)
    rw [show (0 : ℕ) + 1 + n = n + 1 from by ring,
      show (1 : ℕ) + 2 * n = 2 * (n + 1) - 1 from by omega]; finish
  · step fm; step fm
    apply stepStar_trans (rounds 1 (by omega) n 0 1)
    rw [show (0 : ℕ) + 1 + n = n + 1 from by ring,
      show (1 : ℕ) + 2 * n = 2 * (n + 1) - 1 from by omega]; finish

/-- Convert `c` into `b` via repeated `R4`: each step removes two from `c` and adds
one to `b`. The remainder `s` is left untouched. -/
theorem r4chain : ∀ j b d s, (⟨0, b, 2 * j + s, d, 0⟩ : Q) [fm]⊢* ⟨0, b + j, s, d, 0⟩ := by
  intro j; induction j with
  | zero => intro b d s; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ j ih =>
    intro b d s
    rw [show 2 * (j + 1) + s = 2 * j + s + 2 from by ring]
    step fm
    apply stepStar_trans (ih (b + 1) d s)
    rw [show b + (j + 1) = b + 1 + j from by ring]; finish

/-- Odd-remainder tail: `R5,R3,R1,R1` removes the leftover `c = 1` while spending
four units of `b`. -/
theorem tail : ∀ x d, (⟨0, x + 4, 1, d + 1, 0⟩ : Q) [fm]⊢* ⟨0, x, 0, d, 0⟩ := by
  intro x d
  step fm; step fm; step fm; step fm; finish

/-- Canonical advance for even reduced `e = 2*i`: `d' = 4i-1`. -/
theorem macroEven (r i : ℕ) (hr : r ≤ 1) (hi : 1 ≤ i) :
    (⟨0, r, 0, 0, 2 * i⟩ : Q) [fm]⊢* ⟨0, r + i, 0, 4 * i - 1, 0⟩ := by
  apply stepStar_trans (build r hr (2 * i) (by omega))
  rw [show 2 * (2 * i) - 1 = 4 * i - 1 from by omega]
  apply stepStar_trans (r4chain i r (4 * i - 1) 0)
  finish

/-- Canonical advance for odd reduced `e = 2*i+1`: `d' = 4i`. -/
theorem macroOdd (r i : ℕ) (hr : r ≤ 1) (h4 : 4 ≤ r + i) :
    (⟨0, r, 0, 0, 2 * i + 1⟩ : Q) [fm]⊢* ⟨0, r + i - 4, 0, 4 * i, 0⟩ := by
  apply stepStar_trans (build r hr (2 * i + 1) (by omega))
  rw [show 2 * (2 * i + 1) - 1 = 4 * i + 1 from by omega]
  apply stepStar_trans (r4chain i r (4 * i + 1) 1)
  obtain ⟨x, hx⟩ : ∃ x, r + i = x + 4 := ⟨r + i - 4, by omega⟩
  rw [hx]
  apply stepStar_trans (tail x (4 * i))
  rw [show x + 4 - 4 = x from by omega]; finish

/-- Every canonical peak `(0,B,0,D,0)` with `2*B ≤ D` and `20 ≤ D` advances to
another one. -/
theorem advance (B D : ℕ) (h2 : 2 * B ≤ D) (h20 : 20 ≤ D) :
    ∃ B' D', 2 * B' ≤ D' ∧ 20 ≤ D' ∧ (⟨0, B, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, B', 0, D', 0⟩ := by
  obtain ⟨K, r, hr, rfl⟩ : ∃ K r, r ≤ 1 ∧ B = 2 * K + r := ⟨B / 2, B % 2, by omega, by omega⟩
  obtain ⟨E, rfl⟩ : ∃ E, D = K + E := ⟨D - K, by omega⟩
  have hpre : (⟨0, 2 * K + r, 0, K + E, 0⟩ : Q) [fm]⊢⁺ ⟨0, r, 0, 0, E⟩ := by
    obtain ⟨F, hF⟩ : ∃ F, K + E = F + 1 := ⟨K + E - 1, by omega⟩
    rw [hF]
    step fm
    apply stepStar_trans (drain F (2 * K + r) 1)
    rw [show F + 1 = K + E from hF.symm]
    exact reduce K r E
  rcases Nat.even_or_odd E with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨r + i, 4 * i - 1, by omega, by omega, ?_⟩
    apply stepPlus_stepStar_stepPlus hpre
    rw [show i + i = 2 * i from by ring]
    exact macroEven r i hr (by omega)
  · refine ⟨r + i - 4, 4 * i, by omega, by omega, ?_⟩
    apply stepPlus_stepStar_stepPlus hpre
    exact macroOdd r i hr (by omega)

/-- Opening: `c₀` reaches the first canonical peak `(0,8,0,31,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 8, 0, 31, 0⟩ : Q) := by
  execute fm 192

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ B D, 2 * B ≤ D ∧ 20 ≤ D ∧ q = (⟨0, B, 0, D, 0⟩ : Q))
  · rintro q ⟨B, D, h2, h20, rfl⟩
    obtain ⟨B', D', h2', h20', htr⟩ := advance B D h2 h20
    exact ⟨⟨0, B', 0, D', 0⟩, ⟨B', D', h2', h20', rfl⟩, htr⟩
  · exact ⟨8, 31, by omega, by omega, rfl⟩

end Sz23_694_unofficial_46
