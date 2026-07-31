import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #529: [7/30, 363/2, 4/175, 25/11, 7/5]

Vector representation:
```
-1 -1 -1  1  0
-1  1  0  0  2
 2  0 -2 -1  0
 0  0  2  0 -1
 0  0 -1  1  0
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 2k+1, 0, 0, 2k+2+g)`,
with a counter `b = 2k+1` that increments by `2` on every macro-step and a size
register `e`. Restricted to `e` alone the induced map looks Collatz-like (a
`≈ 4/3` growth with mod-3 rounding), but on the *full* two-parameter family it is a
clean affine odometer: writing `e = 2k+2+g`, every canonical state advances to
`(0, 2(k+1)+1, 0, 0, 2(k+1)+2+g')` where `g'` is affine in `(k, g/3)`, dispatched
only on `g mod 3`. Since the counter `b` grows without bound and `e ≥ 2k+2 ≥ 2`
always, the machine can never reach a dead state (`a = c = e = 0`), so it runs
forever.

## Proof structure

Each macro-step `(0,2k+1,0,0,2k+2+g) ⊢⁺ (0,2k+3,0,0,e')` decomposes into:

* **`phaseA`** (`R4` repeated): dump `e` into `c`, giving `c = 2e`.
* **`R5,R3`**: open the grinding loop, landing on `(2, 2k+1, c0+4k, 0, 0)` with
  `c0 = 2g+1`.
* **`superB`** (`R1,R1,R3` super-rounds): spend the counter down to `b = 1`,
  parking `k` units in `d`.
* **`phaseC`** (`R1,R2,R3` rounds): grind `c` down by `3` per round while `e`
  grows by `2` — the base-3 odometer.
* **residue tail** (`R1,R2,R4,R3`) + **`dDrain`** (`R2,R2,R4,R3` repeated) +
  **`final2`** (`R2,R2`): drain `d` back into the counter and refill the next
  canonical state.

`advance` dispatches on `g mod 3` (three affine macros `macro0/1/2`), and
`progress_nonhalt` turns the covered transition table into `¬halts`.

Author: Claude
Tokens used: 163800
-/

namespace Sz23_694_unofficial_529

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+2⟩
  | ⟨a, b, c+2, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- `R4` step with symbolic `c` (used inside `phaseA`). -/
theorem sR4 (b c e : ℕ) : (⟨0, b, c, 0, e+1⟩ : Q) [fm]⊢ ⟨0, b, c+2, 0, e⟩ := by
  rcases c with _ | _ | c <;> rfl

/-- `R5` step with symbolic `c`. -/
theorem sR5 (b c : ℕ) : (⟨0, b, c+1, 0, 0⟩ : Q) [fm]⊢ ⟨0, b, c, 1, 0⟩ := by
  rcases c with _ | c <;> rfl

/-- `R3` step opening the grinding loop. -/
theorem sR3 (b c : ℕ) : (⟨0, b, c+2, 1, 0⟩ : Q) [fm]⊢ ⟨2, b, c, 0, 0⟩ := by
  rfl

/-- `R2` step with symbolic counter `b`. -/
theorem r2a2 (b d e : ℕ) : (⟨2, b, 0, d, e⟩ : Q) [fm]⊢ ⟨1, b+1, 0, d, e+2⟩ := by
  rcases b with _ | b <;> rfl

/-- Dump `e` into `c` via `R4`: `(0,b,c,0,e) ⊢* (0,b,c+2e,0,0)`. -/
theorem phaseA : ∀ e b c, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c+2*e, 0, 0⟩ := by
  intro e
  induction e with
  | zero =>
    intro b c
    rw [show c+2*0 = c from by ring]; finish
  | succ e ih =>
    intro b c
    apply stepStar_trans (step_stepStar (sR4 b c e))
    apply stepStar_trans (ih b (c+2))
    rw [show (c+2)+2*e = c+2*(e+1) from by ring]; finish

/-- Super-rounds (`R1,R1,R3`): spend the counter down to `1`, parking `m` in `d`. -/
theorem superB : ∀ m c d, (⟨2, 2*m+1, c+4*m, d, 0⟩ : Q) [fm]⊢* ⟨2, 1, c, d+m, 0⟩ := by
  intro m
  induction m with
  | zero =>
    intro c d
    rw [show 2*0+1 = 1 from by ring, show c+4*0 = c from by ring,
      show d+0 = d from by ring]; finish
  | succ m ih =>
    intro c d
    rw [show 2*(m+1)+1 = (2*m+1)+2 from by ring, show c+4*(m+1) = (c+4*m)+4 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih c (d+1))
    rw [show (d+1)+m = d+(m+1) from by ring]; finish

/-- Odometer rounds (`R1,R2,R3`): grind `c` by `3`, grow `e` by `2` per round. -/
theorem phaseC : ∀ r c d e, (⟨2, 1, c+3*r, d, e⟩ : Q) [fm]⊢* ⟨2, 1, c, d, e+2*r⟩ := by
  intro r
  induction r with
  | zero =>
    intro c d e
    rw [show c+3*0 = c from by ring, show e+2*0 = e from by ring]; finish
  | succ r ih =>
    intro c d e
    rw [show c+3*(r+1) = (c+3*r)+3 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih c d (e+2))
    rw [show (e+2)+2*r = e+2*(r+1) from by ring]; finish

/-- Drain `d` into the counter (`R2,R2,R4,R3` repeated). -/
theorem dDrain : ∀ n b e, (⟨2, b, 0, n, e⟩ : Q) [fm]⊢* ⟨2, b+2*n, 0, 0, e+3*n⟩ := by
  intro n
  induction n with
  | zero =>
    intro b e
    rw [show b+2*0 = b from by ring, show e+3*0 = e from by ring]; finish
  | succ n ih =>
    intro b e
    apply stepStar_trans (step_stepStar (r2a2 b (n+1) e))
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (b+2) (e+3))
    rw [show (b+2)+2*n = b+2*(n+1) from by ring,
      show (e+3)+3*n = e+3*(n+1) from by ring]; finish

/-- Refill the next canonical state (`R2,R2`). -/
theorem final2 : ∀ b e, (⟨2, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b+2, 0, 0, e+4⟩ := by
  intro b e
  apply stepStar_trans (step_stepStar (r2a2 b 0 e))
  step fm
  rw [show b+2 = (b+1)+1 from by ring, show e+4 = (e+2)+2 from by ring]; finish

/-- Opening: canonical `(0,2k+1,0,0,2k+2+g)` reaches the odometer entry
`(2,1,2g+1,k,0)`. -/
theorem opening (k g : ℕ) :
    (⟨0, 2*k+1, 0, 0, 2*k+2+g⟩ : Q) [fm]⊢⁺ ⟨2, 1, 2*g+1, k, 0⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA (2*k+2+g) (2*k+1) 0)
  rw [show (0:ℕ)+2*(2*k+2+g) = (4*k+3+2*g)+1 from by ring]
  apply step_stepStar_stepPlus (sR5 (2*k+1) (4*k+3+2*g))
  rw [show (4*k+3+2*g:ℕ) = (4*k+1+2*g)+2 from by ring]
  apply stepStar_trans (step_stepStar (sR3 (2*k+1) (4*k+1+2*g)))
  rw [show (4*k+1+2*g:ℕ) = (2*g+1)+4*k from by ring]
  apply stepStar_trans (superB k (2*g+1) 0)
  rw [show (0:ℕ)+k = k from by ring]; finish

/-- Macro for `g ≡ 0 (mod 3)` (`g = 3j`): `e = 2k+2+3j ↦ 3k+4j+5`. -/
theorem macro0 (k j : ℕ) :
    (⟨0, 2*k+1, 0, 0, 2*k+2+3*j⟩ : Q) [fm]⊢⁺ ⟨0, 2*k+3, 0, 0, 3*k+4*j+5⟩ := by
  apply stepPlus_stepStar_stepPlus (opening k (3*j))
  rw [show 2*(3*j)+1 = 1+3*(2*j) from by ring]
  apply stepStar_trans (phaseC (2*j) 1 k 0)
  rw [show (0:ℕ)+2*(2*j) = 4*j from by ring]
  step fm
  step fm
  step fm
  step fm
  apply stepStar_trans (dDrain k 1 (4*j+1))
  apply stepStar_trans (final2 (1+2*k) (4*j+1+3*k))
  rw [show (1+2*k)+2 = 2*k+3 from by ring, show (4*j+1+3*k)+4 = 3*k+4*j+5 from by ring]
  finish

/-- Macro for `g ≡ 1 (mod 3)` (`g = 3j+1`): `e = 2k+2+(3j+1) ↦ 3k+4j+6`. -/
theorem macro1 (k j : ℕ) :
    (⟨0, 2*k+1, 0, 0, 2*k+2+(3*j+1)⟩ : Q) [fm]⊢⁺ ⟨0, 2*k+3, 0, 0, 3*k+4*j+6⟩ := by
  apply stepPlus_stepStar_stepPlus (opening k (3*j+1))
  rw [show 2*(3*j+1)+1 = 0+3*(2*j+1) from by ring]
  apply stepStar_trans (phaseC (2*j+1) 0 k 0)
  rw [show (0:ℕ)+2*(2*j+1) = 4*j+2 from by ring]
  apply stepStar_trans (dDrain k 1 (4*j+2))
  apply stepStar_trans (final2 (1+2*k) (4*j+2+3*k))
  rw [show (1+2*k)+2 = 2*k+3 from by ring, show (4*j+2+3*k)+4 = 3*k+4*j+6 from by ring]
  finish

/-- Macro for `g ≡ 2 (mod 3)` (`g = 3j+2`): `e = 2k+2+(3j+2) ↦ 3k+4j+8`. -/
theorem macro2 (k j : ℕ) :
    (⟨0, 2*k+1, 0, 0, 2*k+2+(3*j+2)⟩ : Q) [fm]⊢⁺ ⟨0, 2*k+3, 0, 0, 3*k+4*j+8⟩ := by
  apply stepPlus_stepStar_stepPlus (opening k (3*j+2))
  rw [show 2*(3*j+2)+1 = 2+3*(2*j+1) from by ring]
  apply stepStar_trans (phaseC (2*j+1) 2 k 0)
  rw [show (0:ℕ)+2*(2*j+1) = 4*j+2 from by ring]
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  apply stepStar_trans (dDrain k 1 (4*j+4))
  apply stepStar_trans (final2 (1+2*k) (4*j+4+3*k))
  rw [show (1+2*k)+2 = 2*k+3 from by ring, show (4*j+4+3*k)+4 = 3*k+4*j+8 from by ring]
  finish

/-- Every canonical state advances to the next one. -/
theorem advance (k g : ℕ) : ∃ g',
    (⟨0, 2*k+1, 0, 0, 2*k+2+g⟩ : Q) [fm]⊢⁺ ⟨0, 2*(k+1)+1, 0, 0, 2*(k+1)+2+g'⟩ := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 3 ∧ g = 3*j+r :=
    ⟨g/3, g%3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · refine ⟨4*j+k+1, ?_⟩
    rw [show 3*j+0 = 3*j from by ring, show 2*(k+1)+1 = 2*k+3 from by ring,
      show 2*(k+1)+2+(4*j+k+1) = 3*k+4*j+5 from by ring]
    exact macro0 k j
  · refine ⟨4*j+k+2, ?_⟩
    rw [show 2*(k+1)+1 = 2*k+3 from by ring,
      show 2*(k+1)+2+(4*j+k+2) = 3*k+4*j+6 from by ring]
    exact macro1 k j
  · refine ⟨4*j+k+4, ?_⟩
    rw [show 2*(k+1)+1 = 2*k+3 from by ring,
      show 2*(k+1)+2+(4*j+k+4) = 3*k+4*j+8 from by ring]
    exact macro2 k j

/-- Opening: `c₀` reaches the first canonical state `(0,1,0,0,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 1, 0, 0, 2⟩ : Q) := by
  execute fm 1

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ k g, q = (⟨0, 2*k+1, 0, 0, 2*k+2+g⟩ : Q))
  · rintro q ⟨k, g, rfl⟩
    obtain ⟨g', htr⟩ := advance k g
    exact ⟨⟨0, 2*(k+1)+1, 0, 0, 2*(k+1)+2+g'⟩, ⟨k+1, g', rfl⟩, htr⟩
  · exact ⟨0, 0, by norm_num⟩

end Sz23_694_unofficial_529
