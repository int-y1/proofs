import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #215: [2/15, 1/42, 99/2, 7/3, 25/11, 2/7]

Vector representation:
```
 1 -1 -1  0  0
-1 -1  0 -1  0
-1  2  0  0  1
 0 -1  0  1  0
 0  0  2  0 -1
 1  0  0 -1  0
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).

## Orbit structure

The reachable orbit runs through a single canonical family `(0, 0, 0, D, E)`
carrying an exponentially growing "size" register `E` (register `5`) and a
Collatz-like "counter" register `D` (register `4`). From a canonical state the
machine (i) drains `E` into `c` doubling it (`R5`), (ii) grows `c` back into `a`
and `e` two-at-a-time (`R6` then `R3,R1,R1` super-rounds), then (iii) runs an
interleaved drain (`R3,R2,R2` super-rounds followed by an `R3`/`R2`/`R4` tail)
that lands on the next canonical state. Every macro-step preserves the linear
invariant `4E' - D' = 6E - D + 3` (the drain phase conserves `2a - b - d + 4e`),
and `D` strictly alternates parity, so the transition table dispatches on
`D mod 2` and `E mod 3`:

* `D = 2s+1` (odd, "d-limited"): `(0,0,0,2s+1, 3s+g) ⊢⁺ (0,0,0, 2g+2, 4s+2g+1)`.
* `D = 2m+2t+4`, `E = 3m+2`: `⊢⁺ (0,0,0, 2t+1, 4m+3)`.
* `D = 2n+2t+4`, `E = 3n+3`: `⊢⁺ (0,0,0, 2t+3, 4n+5)`.
* `D = 2m+2t+2`, `E = 3m+1`: `⊢⁺ (0,0,0, 2t+1, 4m+2)`.

These four macros cover EVERY reachable canonical state (an even `D` is always
"a-limited", `E ≤ ~3D/2`, and an odd `D` is always "d-limited", `E ≥ 3s`;
confirmed by simulation of `10^5` macro-steps).

## Why it never halts: an attracting ratio

Every macro output counter (`2g+2`, `2t+1`, `2t+3`, `2t+1`) is `≥ 1` whenever its branch
parameter is `≥ 0`, so the machine can only halt by a **branch parameter going negative**:
`g = E - 3(D-1)/2 < 0` on an odd step (the state is a-limited instead of d-limited) or
`t < 0` on an even step. Eliminating the parameters, the macros act on `(D,E)` as

* `D` odd  : `(D,E) ↦ (2E-3D+5, 2E-D+2)`;
* `D` even : `(D,E) ↦ (D - 2E/3 + O(1), 4E/3 + O(1))`,

and each output counter has the opposite parity to its input, so the two regimes
**alternate automatically**. On the ratio `ρ = D/E` they act as `ρ ↦ (2-3ρ)/(2-ρ)` and
`ρ ↦ (3ρ-2)/4`, whose composite `ρ ↦ (2-7ρ)/(8-4ρ)` has the *attracting* fixed point
`ρ* = (15-√193)/8 ≈ 0.1384445` (derivative `-48/(8-4ρ*)² ≈ -0.866`). The orbit is therefore
pinned into a wedge around the 2-cycle `{0.1384445, 0.8512593}`, bounded away from the
danger lines `ρ = 2/3` (even steps) and `ρ = 2/3` from below (odd steps); the even-step
safety margin `t ≈ (3D-2E)/6` stays at `≈ 0.0923·E` forever.

Made exact, the region

* **odd window** `D` odd, `E ≤ 80D ∧ 80D ≤ 21E`         (`0.0125 ≤ D/E ≤ 0.2625`)
* **even window** `D` even, `279E ≤ 400D ∧ 400D ≤ 403E`  (`0.6975 ≤ D/E ≤ 1.0075`)

together with the size floor `118 ≤ E` is closed under the macro table (`invStep`), and each
window forces its own regime. Hence the halt case never arises.

## Proof layout

* `edrain` (`R5` doubling `E` into `c`), `grow` (`R3,R1,R1` super-round), `ddrain`
  (`R3,R2,R2` super-round), `afill` (`R3` draining `a` into `b`), `bdrain2` (`R4` draining
  `b` into `d`) — the reusable phase lemmas.
* `macroOdd` / `macroA0` / `macroA1` / `macroA2` — the complete canonical → canonical
  transition table.
* `Inv`, `invStep` — the wedge invariant and its preservation; every branch closes by `omega`.
* `bootstrap` : `c₀ ⊢* (0,0,0,2,1)`; `entry` : nine macro-steps on to `(0,0,0,33,135)`, the
  first canonical state inside the wedge; then `progress_nonhalt`.

Author: Claude Opus 4.8 (phase macros + transition table); Claude Opus 5 (wedge invariant,
non-halting proof)
Tokens used: 132712
-/

namespace Sz23_694_unofficial_215

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Size-doubling drain (`R5` repeated): with `a = b = 0`, every unit of `e`
is moved into `c` as two units. -/
theorem edrain : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+2*e, d, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; rw [show c+2*0 = c from by ring]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+2) d)
    rw [show (c+2)+2*e = c+2*(e+1) from by ring]; finish

/-- Growth super-round (`R3,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to `a` and one to `e`. -/
theorem grow : ∀ p a c d e, (⟨a+1, 0, c+2*p, d, e⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, d, e+p⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show e+0 = e from by ring]
    finish
  | succ p ih =>
    intro a c d e
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c d (e+1))
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (e+1)+p = e+(p+1) from by ring]; finish

/-- Interleaved drain super-round (`R3,R2,R2` repeated): with `b = c = 0`, every
round removes three units of `a` and two of `d`, adding one to `e`. -/
theorem ddrain : ∀ k a d e, (⟨a+3*k, 0, 0, d+2*k, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, e+k⟩ := by
  intro k; induction k with
  | zero =>
    intro a d e
    rw [show a+3*0 = a from by ring, show d+2*0 = d from by ring, show e+0 = e from by ring]
    finish
  | succ k ih =>
    intro a d e
    rw [show a+3*(k+1) = (a+3*k)+1+1+1 from by ring, show d+2*(k+1) = (d+2*k)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a d (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]; finish

/-- `a`-drain (`R3` repeated): with `c = d = 0`, every unit of `a` becomes two
units of `b` and one of `e`. -/
theorem afill : ∀ a b e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b+2*a, 0, 0, e+a⟩ := by
  intro a; induction a with
  | zero => intro b e; rw [show b+2*0 = b from by ring, show e+0 = e from by ring]; finish
  | succ a ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+2) (e+1))
    rw [show (b+2)+2*a = b+2*(a+1) from by ring, show (e+1)+a = e+(a+1) from by ring]; finish

/-- `b`-drain (`R4` repeated): with `a = c = 0`, every unit of `b` becomes a
unit of `d`. -/
theorem bdrain2 : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+b, e⟩ := by
  intro b; induction b with
  | zero => intro d e; rw [show d+0 = d from by ring]; finish
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+1) e)
    rw [show (d+1)+b = d+(b+1) from by ring]; finish

/-- Macro for `D = 2s+1` (odd, d-limited): `(0,0,0,2s+1,3s+g) ⊢⁺ (0,0,0,2g+2,4s+2g+1)`. -/
theorem macroOdd : ∀ s g, (⟨0, 0, 0, 2*s+1, 3*s+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*g+2, 4*s+2*g+1⟩ := by
  intro s g
  apply stepStar_stepPlus_stepPlus (edrain (3*s+g) 0 (2*s+1))
  step fm
  apply stepStar_trans (grow (3*s+g) 0 0 (2*s) 0)
  rw [show (0:ℕ)+1+(3*s+g) = (g+1)+3*s from by ring, show (2:ℕ)*s = 0+2*s from by ring,
      show (0:ℕ)+(3*s+g) = 3*s+g from by ring]
  apply stepStar_trans (ddrain s (g+1) 0 (3*s+g))
  apply stepStar_trans (afill (g+1) 0 ((3*s+g)+s))
  apply stepStar_trans (bdrain2 (0+2*(g+1)) 0 (((3*s+g)+s)+(g+1)))
  rw [show (0:ℕ)+(0+2*(g+1)) = 2*g+2 from by ring,
      show ((3*s+g)+s)+(g+1) = 4*s+2*g+1 from by ring]; finish

/-- Macro for `D = 2m+2t+4`, `E = 3m+2` (even, `E ≡ 2 mod 3`): `⊢⁺ (0,0,0,2t+1,4m+3)`. -/
theorem macroA0 : ∀ m t, (⟨0, 0, 0, 2*m+2*t+4, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*t+1, 4*m+3⟩ := by
  intro m t
  apply stepStar_stepPlus_stepPlus (edrain (3*m+2) 0 (2*m+2*t+4))
  step fm
  apply stepStar_trans (grow (3*m+2) 0 0 (2*m+2*t+3) 0)
  rw [show (0:ℕ)+1+(3*m+2) = 0+3*(m+1) from by ring,
      show (2:ℕ)*m+2*t+3 = (2*t+1)+2*(m+1) from by ring, show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (ddrain (m+1) 0 (2*t+1) (3*m+2))
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]; finish

/-- Macro for `D = 2n+2t+4`, `E = 3n+3` (even, `E ≡ 0 mod 3`): `⊢⁺ (0,0,0,2t+3,4n+5)`. -/
theorem macroA1 : ∀ n t, (⟨0, 0, 0, 2*n+2*t+4, 3*n+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*t+3, 4*n+5⟩ := by
  intro n t
  apply stepStar_stepPlus_stepPlus (edrain (3*n+3) 0 (2*n+2*t+4))
  step fm
  apply stepStar_trans (grow (3*n+3) 0 0 (2*n+2*t+3) 0)
  rw [show (0:ℕ)+1+(3*n+3) = 1+3*(n+1) from by ring,
      show (2:ℕ)*n+2*t+3 = (2*t+1)+2*(n+1) from by ring, show (0:ℕ)+(3*n+3) = 3*n+3 from by ring]
  apply stepStar_trans (ddrain (n+1) 1 (2*t+1) (3*n+3))
  step fm
  apply stepStar_trans (bdrain2 2 (2*t+1) ((3*n+3)+(n+1)+1))
  rw [show (2*t+1)+2 = 2*t+3 from by ring, show (3*n+3)+(n+1)+1 = 4*n+5 from by ring]; finish

/-- Macro for `D = 2m+2t+2`, `E = 3m+1` (even, `E ≡ 1 mod 3`): `⊢⁺ (0,0,0,2t+1,4m+2)`. -/
theorem macroA2 : ∀ m t, (⟨0, 0, 0, 2*m+2*t+2, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*t+1, 4*m+2⟩ := by
  intro m t
  apply stepStar_stepPlus_stepPlus (edrain (3*m+1) 0 (2*m+2*t+2))
  step fm
  apply stepStar_trans (grow (3*m+1) 0 0 (2*m+2*t+1) 0)
  rw [show (0:ℕ)+1+(3*m+1) = 2+3*m from by ring,
      show (2:ℕ)*m+2*t+1 = (2*t+1)+2*m from by ring, show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (ddrain m 2 (2*t+1) (3*m+1))
  rw [show (3*m+1)+m = 4*m+1 from by ring]
  step fm; step fm; step fm; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,1)` (covered by `macroA2`). -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by
  execute fm 3

/-!
### A non-halting invariant

Write a canonical state as `(0,0,0,D,E)`. Each macro produces an output counter of the
opposite parity (`2g+2` from the odd macro, `2t+1`/`2t+3`/`2t+1` from the even ones), so
the two regimes **alternate automatically**; no assumption is needed. Eliminating the
branch parameters, the macros act on `(D,E)` by

* `D` odd  : `(D,E) ↦ (2E-3D+5, 2E-D+2)`, legal iff `g = E - 3(D-1)/2 ≥ 0`;
* `D` even : `(D,E) ↦ (D - 2E/3 + O(1), 4E/3 + O(1))`, legal iff `t ≥ 0`, i.e. `3D ≳ 2E`.

So the halt can only come from a **branch parameter going negative** (`g < 0` on an odd
step, `t < 0` on an even step); the outputs themselves are always `≥ 1`.

On the ratio `ρ = D/E` the two regimes act as `ρ ↦ (2-3ρ)/(2-ρ)` (odd) and
`ρ ↦ (3ρ-2)/4` (even), and the composite `ρ ↦ (2-7ρ)/(8-4ρ)` has the **attracting**
fixed point `ρ* = (15-√193)/8 ≈ 0.1384445` (derivative `-48/(8-4ρ*)² ≈ -0.866`). The orbit
is therefore pinned into a wedge around the 2-cycle `{ρ*, (2-3ρ*)/(2-ρ*)} ≈
{0.1384445, 0.8512593}`, and the dangerous even-step margin `t ≈ (3D-2E)/6` stays at
`≈ 0.0923·E` forever instead of random-walking to `0`.

Made exact, the region

* **odd window** `D` odd, `E ≤ 80D ∧ 80D ≤ 21E`        (`0.0125 ≤ D/E ≤ 0.2625`)
* **even window** `D` even, `279E ≤ 400D ∧ 400D ≤ 403E` (`0.6975 ≤ D/E ≤ 1.0075`)

together with the size floor `118 ≤ E` is closed under the macro table (`invStep`). Each
window forces its own regime (the parity is carried explicitly and every macro flips it),
and the window bounds are exactly what makes `g ≥ 0` resp. `t ≥ 0` provable by `omega`.
Hence the halt case never arises. (The floor is not restrictive: the orbit clears it after
nine macro-steps, and `entry` chains those nine directly from the macro lemmas.)
-/

/-- The invariant wedge. -/
def Inv : Q → Prop := fun q ↦ ∃ d e : ℕ, 118 ≤ e ∧
  ((d % 2 = 1 ∧ e ≤ 80*d ∧ 80*d ≤ 21*e) ∨
   (d % 2 = 0 ∧ 279*e ≤ 400*d ∧ 400*d ≤ 403*e)) ∧ q = (⟨0, 0, 0, d, e⟩ : Q)

/-- The wedge is closed under the macro table. -/
theorem invStep : ∀ q, Inv q → ∃ q', Inv q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨d, e, he, (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩), rfl⟩
  · -- odd counter: `80d ≤ 21e` gives the d-limited regime `e ≥ 3s`
    obtain ⟨s, rfl⟩ : ∃ s, d = 2*s+1 := ⟨d/2, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, e = 3*s+g := ⟨e-3*s, by omega⟩
    exact ⟨_, ⟨2*g+2, 4*s+2*g+1, by omega, Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩,
      macroOdd s g⟩
  · -- even counter: `279e ≤ 400d` gives the a-limited regime `t ≥ 0`; split on `e % 3`
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ e = 3*k + r := ⟨e/3, e%3, by omega, by omega⟩
    rcases r with _ | _ | _ | r
    · obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ t, d = 2*n+2*t+4 := ⟨(d-2*n-4)/2, by omega⟩
      refine ⟨_, ⟨2*t+3, 4*n+5, by omega, Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩, ?_⟩
      have h := macroA1 n t; rwa [show 3*(n+1)+0 = 3*n+3 from by ring]
    · obtain ⟨t, rfl⟩ : ∃ t, d = 2*k+2*t+2 := ⟨(d-2*k-2)/2, by omega⟩
      exact ⟨_, ⟨2*t+1, 4*k+2, by omega, Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩,
        macroA2 k t⟩
    · obtain ⟨t, rfl⟩ : ∃ t, d = 2*k+2*t+4 := ⟨(d-2*k-4)/2, by omega⟩
      exact ⟨_, ⟨2*t+1, 4*k+3, by omega, Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩,
        macroA0 k t⟩
    · omega

/-- The orbit reaches the wedge after nine macro-steps. -/
theorem entry : c₀ [fm]⊢* (⟨0, 0, 0, 33, 135⟩ : Q) := by
  apply stepStar_trans bootstrap
  have h0 : (⟨0, 0, 0, 2, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 1, 2⟩ := by
    have h := macroA2 0 0; norm_num at h; exact h
  have h1 : (⟨0, 0, 0, 1, 2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6, 5⟩ := by
    have h := macroOdd 0 2; norm_num at h; exact h
  have h2 : (⟨0, 0, 0, 6, 5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 1, 7⟩ := by
    have h := macroA0 1 0; norm_num at h; exact h
  have h3 : (⟨0, 0, 0, 1, 7⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16, 15⟩ := by
    have h := macroOdd 0 7; norm_num at h; exact h
  have h4 : (⟨0, 0, 0, 16, 15⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7, 21⟩ := by
    have h := macroA1 4 2; norm_num at h; exact h
  have h5 : (⟨0, 0, 0, 7, 21⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 26, 37⟩ := by
    have h := macroOdd 3 12; norm_num at h; exact h
  have h6 : (⟨0, 0, 0, 26, 37⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 1, 50⟩ := by
    have h := macroA2 12 0; norm_num at h; exact h
  have h7 : (⟨0, 0, 0, 1, 50⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 102, 101⟩ := by
    have h := macroOdd 0 50; norm_num at h; exact h
  have h8 : (⟨0, 0, 0, 102, 101⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 33, 135⟩ := by
    have h := macroA0 33 16; norm_num at h; exact h
  exact stepPlus_stepStar (stepPlus_trans h0 (stepPlus_trans h1 (stepPlus_trans h2
    (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans h5 (stepPlus_trans h6
    (stepPlus_trans h7 h8))))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts entry
  exact progress_nonhalt (fm := fm) Inv invStep
    ⟨33, 135, by omega, Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩

end Sz23_694_unofficial_215
