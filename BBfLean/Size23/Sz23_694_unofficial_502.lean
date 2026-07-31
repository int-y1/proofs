import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #502: [7/15, 81/385, 22/3, 5/11, 33/2]

Vector representation:
```
 0 -1 -1  1  0
 0  4 -1 -1 -1
 1 -1  0  0  1
 0  0  1  0 -1
-1  1  0  0  1
```

This Fractran program does NOT halt.

## Orbit structure

This machine has the same rule *set* as #484; only the priority order of the two
non-`R1` rules that consume `b` versus `c,d,e` is swapped. That swap is behaviorally
inert (whenever both could fire, `b ≥ 1 ∧ c ≥ 1` holds, so the highest-priority rule
`R1` preempts both), so the orbit is identical. The reachable orbit runs through the
canonical family `(a, 0, 0, 0, 2·E)` (registers `b`, `c`, `d` empty, `e` even). A
naive look at the sub-map on `e` alone is Collatz-like (ratios near `4/3` with
irregular rounding), but on the full family the machine advances by a clean affine
odometer dispatched on `E mod 3`. Writing `E = 3·M + r`, every canonical state steps
to another canonical state with `E' = 4·M + r + 1` (so `E` grows by a factor `≈ 4/3`
and never collapses) while the size register `a` is a passive accumulator that only
ever increases. Since `E` is strictly increasing and unbounded, the machine runs
forever.

## Proof structure

Each canonical macro-step decomposes into four reusable phases: an **`e`-drain**
(`edrain`, `R4` repeated moving all of `e` into `c`); a **`c`-drain super-round**
(`roundStep`/`rounds`, spending one unit of `a` to convert six units of `c` into four
units of `d`); a residue-specific **tail** (`tail0`/`tail2`/`tail4`, selected by
`c mod 6 ∈ {0,2,4}`); and a **chain escalator** (`chain`, per unit of `d`, refilling
`a` and `e` for the next canonical state). `macro_r0`/`macro_r1`/`macro_r2` assemble
these for each residue `r = E mod 3`, `advance` dispatches on `E mod 3`, and
`progress_nonhalt` turns the covered transition table into `¬halts`.

Author: Claude
Tokens used: 54764
-/

namespace Sz23_694_unofficial_502

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a, b+4, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- `e`-drain (`R4` repeated): with `b = d = 0`, all of `e` is moved into `c`. -/
theorem edrain : ∀ e c a, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c + e, 0, 0⟩ := by
  intro e; induction e with
  | zero => intro c a; rw [show c + 0 = c from by ring]; finish
  | succ e ih =>
    intro c a
    step fm
    apply stepStar_trans (ih (c + 1) a)
    rw [show (c + 1) + e = c + (e + 1) from by ring]; finish

/-- One `c`-drain super-round: spends one unit of `a` to convert six units of `c`
into four units of `d`. -/
theorem roundStep (A c d : ℕ) : (⟨A + 1, 0, c + 6, d, 0⟩ : Q) [fm]⊢* ⟨A, 0, c, d + 4, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- `m` super-rounds: `(A+m, 0, c+6m, d, 0) ⊢* (A, 0, c, d+4m, 0)`. -/
theorem rounds : ∀ m A c d, (⟨A + m, 0, c + 6 * m, d, 0⟩ : Q) [fm]⊢* ⟨A, 0, c, d + 4 * m, 0⟩ := by
  intro m; induction m with
  | zero =>
    intro A c d
    rw [show A + 0 = A from by ring, show c + 6 * 0 = c from by ring,
      show d + 4 * 0 = d from by ring]; finish
  | succ m ih =>
    intro A c d
    rw [show A + (m + 1) = (A + m) + 1 from by ring,
      show c + 6 * (m + 1) = (c + 6 * m) + 6 from by ring]
    apply stepStar_trans (roundStep (A + m) (c + 6 * m) d)
    apply stepStar_trans (ih A c (d + 4))
    rw [show (d + 4) + 4 * m = d + 4 * (m + 1) from by ring]; finish

/-- Tail for `c ≡ 0 (mod 6)`: refills `e` by two. -/
theorem tail0 (A d : ℕ) : (⟨A + 1, 0, 0, d, 0⟩ : Q) [fm]⊢⁺ ⟨A + 1, 0, 0, d, 2⟩ := by
  step fm; step fm; finish

/-- Tail for `c ≡ 2 (mod 6)`. -/
theorem tail2 (A d : ℕ) : (⟨A + 1, 0, 2, d, 0⟩ : Q) [fm]⊢⁺ ⟨A + 4, 0, 0, d, 4⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Tail for `c ≡ 4 (mod 6)`. -/
theorem tail4 (A d : ℕ) : (⟨A + 1, 0, 4, d, 0⟩ : Q) [fm]⊢⁺ ⟨A + 2, 0, 0, d + 2, 2⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Chain escalator (per unit of `d`): drains `d`, growing `a` and `e`. -/
theorem chain : ∀ D a E, (⟨a, 0, 0, D, E + 2⟩ : Q) [fm]⊢* ⟨a + 4 * D, 0, 0, 0, E + 2 + 2 * D⟩ := by
  intro D; induction D with
  | zero =>
    intro a E
    rw [show a + 4 * 0 = a from by ring, show E + 2 + 2 * 0 = E + 2 from by ring]; finish
  | succ D ih =>
    intro a E
    step fm; step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (a + 4) (E + 2))
    rw [show (a + 4) + 4 * D = a + 4 * (D + 1) from by ring,
      show (E + 2) + 2 + 2 * D = E + 2 + 2 * (D + 1) from by ring]; finish

/-- Canonical advance for `E ≡ 0 (mod 3)`: `E = 3M ↦ 4M+1`, `a ↦ a+15M`. -/
theorem macro_r0 (A M : ℕ) :
    (⟨A + 1 + M, 0, 0, 0, 6 * M⟩ : Q) [fm]⊢⁺ ⟨A + 1 + 16 * M, 0, 0, 0, 8 * M + 2⟩ := by
  have h1 : (⟨A + 1 + M, 0, 0, 0, 6 * M⟩ : Q) [fm]⊢* ⟨A + 1, 0, 0, 4 * M, 0⟩ := by
    apply stepStar_trans (edrain (6 * M) 0 (A + 1 + M))
    have hr := rounds M (A + 1) 0 0
    rw [show (0 : ℕ) + 4 * M = 4 * M from by ring] at hr
    exact hr
  have h3 : (⟨A + 1, 0, 0, 4 * M, 2⟩ : Q) [fm]⊢* ⟨A + 1 + 16 * M, 0, 0, 0, 8 * M + 2⟩ := by
    have hc := chain (4 * M) (A + 1) 0
    rw [show (0 : ℕ) + 2 = 2 from by ring, show (A + 1) + 4 * (4 * M) = A + 1 + 16 * M from by ring,
      show (0 : ℕ) + 2 + 2 * (4 * M) = 8 * M + 2 from by ring] at hc
    exact hc
  exact stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus h1 (tail0 A (4 * M))) h3

/-- Canonical advance for `E ≡ 1 (mod 3)`: `E = 3M+1 ↦ 4M+2`, `a ↦ a+15M+3`. -/
theorem macro_r1 (A M : ℕ) :
    (⟨A + 1 + M, 0, 0, 0, 6 * M + 2⟩ : Q) [fm]⊢⁺ ⟨A + 4 + 16 * M, 0, 0, 0, 8 * M + 4⟩ := by
  have h1 : (⟨A + 1 + M, 0, 0, 0, 6 * M + 2⟩ : Q) [fm]⊢* ⟨A + 1, 0, 2, 4 * M, 0⟩ := by
    apply stepStar_trans (edrain (6 * M + 2) 0 (A + 1 + M))
    rw [show (0 : ℕ) + (6 * M + 2) = 2 + 6 * M from by ring]
    have hr := rounds M (A + 1) 2 0
    rw [show (0 : ℕ) + 4 * M = 4 * M from by ring] at hr
    exact hr
  have h3 : (⟨A + 4, 0, 0, 4 * M, 4⟩ : Q) [fm]⊢* ⟨A + 4 + 16 * M, 0, 0, 0, 8 * M + 4⟩ := by
    have hc := chain (4 * M) (A + 4) 2
    rw [show (2 : ℕ) + 2 = 4 from by ring, show (A + 4) + 4 * (4 * M) = A + 4 + 16 * M from by ring,
      show (2 : ℕ) + 2 + 2 * (4 * M) = 8 * M + 4 from by ring] at hc
    exact hc
  exact stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus h1 (tail2 A (4 * M))) h3

/-- Canonical advance for `E ≡ 2 (mod 3)`: `E = 3M+2 ↦ 4M+3`, `a ↦ a+15M+9`. -/
theorem macro_r2 (A M : ℕ) :
    (⟨A + 1 + M, 0, 0, 0, 6 * M + 4⟩ : Q) [fm]⊢⁺ ⟨A + 16 * M + 10, 0, 0, 0, 8 * M + 6⟩ := by
  have h1 : (⟨A + 1 + M, 0, 0, 0, 6 * M + 4⟩ : Q) [fm]⊢* ⟨A + 1, 0, 4, 4 * M, 0⟩ := by
    apply stepStar_trans (edrain (6 * M + 4) 0 (A + 1 + M))
    rw [show (0 : ℕ) + (6 * M + 4) = 4 + 6 * M from by ring]
    have hr := rounds M (A + 1) 4 0
    rw [show (0 : ℕ) + 4 * M = 4 * M from by ring] at hr
    exact hr
  have h3 : (⟨A + 2, 0, 0, 4 * M + 2, 2⟩ : Q) [fm]⊢* ⟨A + 16 * M + 10, 0, 0, 0, 8 * M + 6⟩ := by
    have hc := chain (4 * M + 2) (A + 2) 0
    rw [show (0 : ℕ) + 2 = 2 from by ring,
      show (A + 2) + 4 * (4 * M + 2) = A + 16 * M + 10 from by ring,
      show (0 : ℕ) + 2 + 2 * (4 * M + 2) = 8 * M + 6 from by ring] at hc
    exact hc
  exact stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus h1 (tail4 A (4 * M))) h3

/-- Every canonical state `(a, 0, 0, 0, 2E)` with `1 ≤ E ≤ a` advances to another such
canonical state. -/
theorem advance (a E : ℕ) (hE : 1 ≤ E) (haE : E ≤ a) :
    ∃ a' E', 1 ≤ E' ∧ E' ≤ a' ∧ (⟨a, 0, 0, 0, 2 * E⟩ : Q) [fm]⊢⁺ ⟨a', 0, 0, 0, 2 * E'⟩ := by
  obtain ⟨M, r, hr, rfl⟩ : ∃ M r, r < 3 ∧ E = 3 * M + r :=
    ⟨E / 3, E % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod E 3).symm⟩
  interval_cases r
  · obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 + M := ⟨a - 1 - M, by omega⟩
    refine ⟨A + 1 + 16 * M, 4 * M + 1, by omega, by omega, ?_⟩
    rw [show 2 * (3 * M + 0) = 6 * M from by ring, show 2 * (4 * M + 1) = 8 * M + 2 from by ring]
    exact macro_r0 A M
  · obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 + M := ⟨a - 1 - M, by omega⟩
    refine ⟨A + 4 + 16 * M, 4 * M + 2, by omega, by omega, ?_⟩
    rw [show 2 * (3 * M + 1) = 6 * M + 2 from by ring, show 2 * (4 * M + 2) = 8 * M + 4 from by ring]
    exact macro_r1 A M
  · obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 + M := ⟨a - 1 - M, by omega⟩
    refine ⟨A + 16 * M + 10, 4 * M + 3, by omega, by omega, ?_⟩
    rw [show 2 * (3 * M + 2) = 6 * M + 4 from by ring, show 2 * (4 * M + 3) = 8 * M + 6 from by ring]
    exact macro_r2 A M

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨1, 0, 0, 0, 2⟩ : Q)) (by execute fm 2)
  apply progress_nonhalt (fun q => ∃ a E, 1 ≤ E ∧ E ≤ a ∧ q = (⟨a, 0, 0, 0, 2 * E⟩ : Q))
  · rintro q ⟨a, E, hE, haE, rfl⟩
    obtain ⟨a', E', hE', haE', htr⟩ := advance a E hE haE
    exact ⟨⟨a', 0, 0, 0, 2 * E'⟩, ⟨a', E', hE', haE', rfl⟩, htr⟩
  · exact ⟨1, 1, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_502
