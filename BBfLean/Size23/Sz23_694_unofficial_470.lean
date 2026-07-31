import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #470: [7/15, 1/42, 1089/7, 2/3, 5/11, 7/2]

Vector representation:
```
 0 -1 -1  1  0
-1 -1  0 -1  0
 0  2  0 -1  2
 1 -1  0  0  0
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).

## Orbit structure

This machine is the register relabelling of #214 that swaps registers `a` and
`d` (positions `1` and `4`): `fm = σ ∘ fm₂₁₄ ∘ σ` with `σ` the transposition of
those two coordinates. The orbit therefore runs through the canonical family
`(a, 0, c, 0, 0)` carrying an exponentially growing "size" register `c`
(register `3`, always even) and a "counter" register `a` (register `1`).
Starting from `c₀` the machine reaches `(2,0,2,0,0)` after six opening steps,
and every canonical state maps to the next by a clean macro-step. Writing
`h = c - 3a + 5`, the transition is a piecewise map governed by the sign of `h`:

* `h ≥ 1` (regime B, `c > 3a - 5`) : `(a,0,c,0,0) ⊢⁺ (c-3a+5, 0, 2c-2a+4, 0, 0)`
  — `c` roughly doubles while the counter jumps to `a' = h`.
* `h ≤ -1` (regime A, `c ≤ 3a - 6`) : a base-`3` odometer on `c` that multiplies
  `c` by about `4/3` while draining the counter `a` down by about `2c/3`, with the
  exact affine rule selected by `c mod 3`.

The machine HALTS iff the orbit ever lands exactly on the boundary `c = 3a - 5`
(`h = 0`): there the intertwined `R3/R2` drain empties `a` and `d` simultaneously
and, after `R5` drains the residual `e` into `c`, the state gets stuck at
`(0,0,c',0,0)` (all of `a,b,d,e` zero, no rule can fire).

## Why it never halts: an attracting ratio

The counter looks like a Collatz-style walk, but the *ratio* `ρ = c/a` is not. On
`ρ` the two regimes act (to leading order) as

* regime B (`ρ ≳ 3`): `ρ ↦ (2ρ-2)/(ρ-3)`   — landing below `3`
* regime A (`ρ ≲ 3`): `ρ ↦ 4ρ/(3-ρ)`       — landing back above `3`

so the two regimes **strictly alternate**, and the composite `ρ ↦ (8ρ-8)/(ρ-7)`
has the *attracting* fixed point `ρ* = (15+√193)/2 ≈ 14.4462` (derivative
`-48/(ρ*-7)² ≈ -0.8657`). The orbit is therefore pinned into a wedge around the
2-cycle `{ρ*, (2ρ*-2)/(ρ*-3)} ≈ {14.4462, 2.34943}`, which is bounded away from
the halt line `ρ = 3` on *both* sides: the margin `|c - 3a + 5|` stays proportional
to `c` forever instead of random-walking onto `0`.

Made exact, the region (`c` even)

* **regime-B window** `8a ≤ c ≤ 100a`
* **regime-A window** `101a ≤ 50c ∧ 25c ≤ 71a`  (`2.02 ≤ c/a ≤ 2.84`)

together with the size floor `400 ≤ c` is closed under the macro table (`invStep`).
Each window forces its own regime — the `B` window gives `c ≥ 8a > 3a - 5` and the
`A` window gives `c ≤ 2.84 a ≤ 3a - 6` once `c ≥ 400` — so the alternation is a
*consequence* of the invariant rather than an assumption, and in particular the
halt line `c = 3a - 5` is never met. (The floor is not restrictive: the orbit
clears it after ten macro-steps, and `entry` chains those ten directly.)

## Proof layout

* `pump` (the `R3,R1,R1` super-round draining `c` into the counter and `e`),
  `spraydrain` (the `R3,R2,R2` super-round with a conserved quantity), `spray`
  (the `R3` carry drain rebuilding `b` from the counter), `drain4` (the `R4`
  transfer of `b`) and `drain5` (the `R5` transfer of `e` into `c`) — the
  reusable phase lemmas.
* `macroA0/1/2` : regime-A odometer steps for `c ≡ 0, 2, 4 (mod 6)` (`c` even).
* `macroBeven` / `macroBodd` : the regime-B doubling steps for the two parities of
  the counter `a`. Together the five macros cover EVERY `(c, a)` with `c` even,
  `a ≥ 1` and `c ≠ 3a - 5`.
* `Inv`, `invStep` — the wedge invariant and its preservation; every branch closes
  by `omega`.
* `bootstrap` : `c₀ ⊢* (2,0,2,0,0)`; `entry` : ten macro-steps on to `(176,0,478,0,0)`,
  the first canonical state inside the wedge; then `progress_nonhalt`.

Author: Claude Opus 4.8 (phase macros + transition table); Claude Opus 5 (wedge invariant, non-halting proof)
Tokens used: 67895
-/

namespace Sz23_694_unofficial_470

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+2⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Pump super-round (`R3,R1,R1` repeated): with `b = 0`, every two units of `c`
move one unit into the counter and two into `e`. -/
theorem pump : ∀ m a D e, (⟨ D, 0, 2*m,a+1, e⟩ : Q) [fm]⊢* ⟨ D, 0, 0,a+1+m, e+2*m⟩ := by
  intro m
  induction m with
  | zero => intro a D e; rw [show a+1+0 = a+1 from by ring, show 2*0 = 0 from by ring,
      show e+2*0 = e from by ring]; finish
  | succ m ih =>
    intro a D e
    rw [show 2*(m+1) = ((2*m+1)+1) from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) D (e+2))
    rw [show a+1+1+m = a+1+(m+1) from by ring, show e+2+2*m = e+2*(m+1) from by ring]
    finish

/-- Spray-drain super-round (`R3,R2,R2` repeated): with `b = c = 0`, every three
units of the counter and two units of `d` add two to `e`. -/
theorem spraydrain : ∀ r A D e, (⟨ D+2*r, 0, 0,A+3*r, e⟩ : Q) [fm]⊢* ⟨ D, 0, 0,A, e+2*r⟩ := by
  intro r
  induction r with
  | zero => intro A D e; rw [show A+3*0 = A from by ring, show D+2*0 = D from by ring,
      show e+2*0 = e from by ring]; finish
  | succ r ih =>
    intro A D e
    rw [show A+3*(r+1) = ((A+3*r)+2)+1 from by ring, show D+2*(r+1) = ((D+2*r)+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A D (e+2))
    rw [show e+2+2*r = e+2*(r+1) from by ring]
    finish

/-- Carry drain (`R3` repeated): with `c = d = 0`, every unit of the counter adds
two to `b` and two to `e`. -/
theorem spray : ∀ A b e, (⟨ 0, b, 0,A, e⟩ : Q) [fm]⊢* ⟨ 0, b+2*A, 0,0, e+2*A⟩ := by
  intro A
  induction A with
  | zero => intro b e; rw [show b+2*0 = b from by ring, show e+2*0 = e from by ring]; finish
  | succ A ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+2) (e+2))
    rw [show b+2+2*A = b+2*(A+1) from by ring, show e+2+2*A = e+2*(A+1) from by ring]
    finish

/-- Register-transfer drain (`R4` repeated): with `a = c = 0`, every unit of `b`
is moved into the counter. -/
theorem drain4 : ∀ b D e, (⟨ D, b, 0,0, e⟩ : Q) [fm]⊢* ⟨ D+b, 0, 0,0, e⟩ := by
  intro b
  induction b with
  | zero => intro D e; rw [show D+0 = D from by ring]; finish
  | succ b ih =>
    intro D e
    step fm
    apply stepStar_trans (ih (D+1) e)
    rw [show D+1+b = D+(b+1) from by ring]
    finish

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `e`
is moved into `c`. -/
theorem drain5 : ∀ e c D, (⟨ D, 0, c,0, e⟩ : Q) [fm]⊢* ⟨ D, 0, c+e,0, 0⟩ := by
  intro e
  induction e with
  | zero => intro c D; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro c D
    step fm
    apply stepStar_trans (ih (c+1) D)
    rw [show c+1+e = c+(e+1) from by ring]
    finish

/-- Regime-A macro, `c ≡ 0 (mod 6)`: `(2v+2+j,0,6v,0,0) ⊢⁺ (j+3,0,8v+2,0,0)`. -/
theorem macroA0 : ∀ v j, (⟨ 2*v+2+j, 0, 6*v,0, 0⟩ : Q) [fm]⊢⁺ ⟨ j+3, 0, 8*v+2,0, 0⟩ := by
  intro v j
  rw [show 2*v+2+j = (2*v+1+j)+1 from by ring, show 6*v = 2*(3*v) from by ring]
  step fm
  apply stepStar_trans (pump (3*v) 0 (2*v+1+j) 0)
  rw [show 0+1+3*v = 1+3*v from by ring, show 2*v+1+j = (1+j)+2*v from by ring,
      show 0+2*(3*v) = 6*v from by ring]
  apply stepStar_trans (spraydrain v 1 (1+j) (6*v))
  step fm
  apply stepStar_trans (drain4 2 (1+j) (6*v+2*v+2))
  apply stepStar_trans (drain5 (6*v+2*v+2) 0 ((1+j)+2))
  rw [show 0+(6*v+2*v+2) = 8*v+2 from by ring, show (1+j)+2 = j+3 from by ring]
  finish

/-- Regime-A macro, `c ≡ 2 (mod 6)`: `(2v+3+j,0,6v+2,0,0) ⊢⁺ (j+2,0,8v+4,0,0)`. -/
theorem macroA1 : ∀ v j, (⟨ 2*v+3+j, 0, 6*v+2,0, 0⟩ : Q) [fm]⊢⁺ ⟨ j+2, 0, 8*v+4,0, 0⟩ := by
  intro v j
  rw [show 2*v+3+j = (2*v+2+j)+1 from by ring, show 6*v+2 = 2*(3*v+1) from by ring]
  step fm
  apply stepStar_trans (pump (3*v+1) 0 (2*v+2+j) 0)
  rw [show 0+1+(3*v+1) = 2+3*v from by ring, show 2*v+2+j = (j+2)+2*v from by ring,
      show 0+2*(3*v+1) = 6*v+2 from by ring]
  apply stepStar_trans (spraydrain v 2 (j+2) (6*v+2))
  step fm; step fm
  apply stepStar_trans (drain4 1 (j+1) (6*v+2+2*v+2))
  apply stepStar_trans (drain5 (6*v+2+2*v+2) 0 ((j+1)+1))
  rw [show 0+(6*v+2+2*v+2) = 8*v+4 from by ring, show (j+1)+1 = j+2 from by ring]
  finish

/-- Regime-A macro, `c ≡ 4 (mod 6)`: `(2v+4+j,0,6v+4,0,0) ⊢⁺ (j+1,0,8v+6,0,0)`. -/
theorem macroA2 : ∀ v j, (⟨ 2*v+4+j, 0, 6*v+4,0, 0⟩ : Q) [fm]⊢⁺ ⟨ j+1, 0, 8*v+6,0, 0⟩ := by
  intro v j
  rw [show 2*v+4+j = (2*v+3+j)+1 from by ring, show 6*v+4 = 2*(3*v+2) from by ring]
  step fm
  apply stepStar_trans (pump (3*v+2) 0 (2*v+3+j) 0)
  rw [show 0+1+(3*v+2) = 0+3*(v+1) from by ring, show 2*v+3+j = (1+j)+2*(v+1) from by ring,
      show 0+2*(3*v+2) = 6*v+4 from by ring]
  apply stepStar_trans (spraydrain (v+1) 0 (1+j) (6*v+4))
  apply stepStar_trans (drain5 (6*v+4+2*(v+1)) 0 (1+j))
  rw [show 0+(6*v+4+2*(v+1)) = 8*v+6 from by ring, show 1+j = j+1 from by ring]
  finish

/-- Regime-B macro, counter `a` odd (`a = 2t+1`):
`(2t+1,0,6t+2s,0,0) ⊢⁺ (2s+2,0,8t+4s+2,0,0)`. -/
theorem macroBeven : ∀ t s, (⟨ 2*t+1, 0, 6*t+2*s,0, 0⟩ : Q) [fm]⊢⁺ ⟨ 2*s+2, 0, 8*t+4*s+2,0, 0⟩ := by
  intro t s
  rw [show 2*t+1 = (2*t)+1 from by ring, show 6*t+2*s = 2*(3*t+s) from by ring]
  step fm
  apply stepStar_trans (pump (3*t+s) 0 (2*t) 0)
  rw [show 0+1+(3*t+s) = (1+s)+3*t from by ring, show (2*t : ℕ) = 0+2*t from by ring,
      show 0+2*(3*t+s) = 6*t+2*s from by ring]
  apply stepStar_trans (spraydrain t (1+s) 0 (6*t+2*s))
  apply stepStar_trans (spray (1+s) 0 (6*t+2*s+2*t))
  apply stepStar_trans (drain4 (0+2*(1+s)) 0 (6*t+2*s+2*t+2*(1+s)))
  apply stepStar_trans (drain5 (6*t+2*s+2*t+2*(1+s)) 0 (0+(0+2*(1+s))))
  rw [show 0+(6*t+2*s+2*t+2*(1+s)) = 8*t+4*s+2 from by ring,
      show 0+(0+2*(1+s)) = 2*s+2 from by ring]
  finish

/-- Regime-B macro, counter `a` even (`a = 2t+2`):
`(2t+2,0,6t+2s+2,0,0) ⊢⁺ (2s+1,0,8t+4s+4,0,0)`. -/
theorem macroBodd : ∀ t s, (⟨ 2*t+2, 0, 6*t+2*s+2,0, 0⟩ : Q) [fm]⊢⁺ ⟨ 2*s+1, 0, 8*t+4*s+4,0, 0⟩ := by
  intro t s
  rw [show 2*t+2 = (2*t+1)+1 from by ring, show 6*t+2*s+2 = 2*(3*t+s+1) from by ring]
  step fm
  apply stepStar_trans (pump (3*t+s+1) 0 (2*t+1) 0)
  rw [show 0+1+(3*t+s+1) = (s+2)+3*t from by ring, show 2*t+1 = 1+2*t from by ring,
      show 0+2*(3*t+s+1) = 6*t+2*s+2 from by ring]
  apply stepStar_trans (spraydrain t (s+2) 1 (6*t+2*s+2))
  step fm; step fm
  apply stepStar_trans (spray s 1 (6*t+2*s+2+2*t+2))
  apply stepStar_trans (drain4 (1+2*s) 0 (6*t+2*s+2+2*t+2+2*s))
  apply stepStar_trans (drain5 (6*t+2*s+2+2*t+2+2*s) 0 (0+(1+2*s)))
  rw [show 0+(6*t+2*s+2+2*t+2+2*s) = 8*t+4*s+4 from by ring,
      show 0+(1+2*s) = 2*s+1 from by ring]
  finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,2,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 2, 0, 0⟩ : Q) := by
  execute fm 6

/-!
### A non-halting invariant

Write a canonical state as `⟨a, 0, c, 0, 0⟩` with `c` even. The macro map on the
ratio `ρ = c/a` is `ρ ↦ (2ρ-2)/(ρ-3)` in regime B (`c ≥ 3a-4`) and
`ρ ↦ 4ρ/(3-ρ)` in regime A (`c ≤ 3a-6`), so the composite `ρ ↦ (8ρ-8)/(ρ-7)` has
the **attracting** fixed point `ρ* = (15+√193)/2 ≈ 14.4462` (derivative `≈ -0.8657`).
The orbit alternates strictly between the two regimes and is pinned into a wedge
around the 2-cycle `{14.4462, 2.34943}`, bounded away from the halt line `ρ = 3`.

Concretely, the region

* **regime-B window** `8a ≤ c ∧ c ≤ 100a`
* **regime-A window** `101a ≤ 50c ∧ 25c ≤ 71a`

together with `400 ≤ c` and `c` even is closed under the macro table, and each
window forces its own regime, so the alternation is a consequence rather than an
assumption. The halting boundary `c = 3a - 5` lies strictly between the two
windows and is therefore never reached.
-/

/-- The invariant wedge. -/
def Inv : Q → Prop := fun q ↦ ∃ C D : ℕ, 400 ≤ C ∧ C % 2 = 0 ∧
  ((8*D ≤ C ∧ C ≤ 100*D) ∨ (101*D ≤ 50*C ∧ 25*C ≤ 71*D)) ∧ q = (⟨D, 0, C, 0, 0⟩ : Q)

/-- The wedge is closed under the macro table. -/
theorem invStep : ∀ q, Inv q → ∃ q', Inv q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨C, D, hc, hp, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩
  · -- regime B: `8a ≤ c` puts the state well past the boundary; dispatch on the counter mod 2
    have hd : D % 2 = 0 ∨ D % 2 = 1 := by omega
    rcases hd with hd | hd
    · obtain ⟨t, rfl⟩ : ∃ t, D = 2*t+2 := ⟨D/2 - 1, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, C = 6*t+2*s+2 := ⟨(C - 6*t - 2)/2, by omega⟩
      exact ⟨_, ⟨8*t+4*s+4, 2*s+1, by omega, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩,
        macroBodd t s⟩
    · obtain ⟨t, rfl⟩ : ∃ t, D = 2*t+1 := ⟨D/2, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, C = 6*t+2*s := ⟨(C - 6*t)/2, by omega⟩
      exact ⟨_, ⟨8*t+4*s+2, 2*s+2, by omega, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩,
        macroBeven t s⟩
  · -- regime A: `25c ≤ 71a` puts the state below the boundary; dispatch on the size mod 6
    obtain ⟨v, r, hr, rfl⟩ : ∃ v r, r < 6 ∧ C = 6*v + r := ⟨C/6, C%6, by omega, by omega⟩
    rcases r with _ | _ | _ | _ | _ | _ | r
    · obtain ⟨j, rfl⟩ : ∃ j, D = 2*v+2+j := ⟨D - 2*v - 2, by omega⟩
      refine ⟨_, ⟨8*v+2, j+3, by omega, by omega, Or.inl ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      have h := macroA0 v j; rwa [show 6*v+0 = 6*v from by ring]
    · omega
    · obtain ⟨j, rfl⟩ : ∃ j, D = 2*v+3+j := ⟨D - 2*v - 3, by omega⟩
      exact ⟨_, ⟨8*v+4, j+2, by omega, by omega, Or.inl ⟨by omega, by omega⟩, rfl⟩, macroA1 v j⟩
    · omega
    · obtain ⟨j, rfl⟩ : ∃ j, D = 2*v+4+j := ⟨D - 2*v - 4, by omega⟩
      exact ⟨_, ⟨8*v+6, j+1, by omega, by omega, Or.inl ⟨by omega, by omega⟩, rfl⟩, macroA2 v j⟩
    · omega
    · omega

/-- The orbit reaches the wedge after ten macro-steps. -/
theorem entry : c₀ [fm]⊢* (⟨176, 0, 478, 0, 0⟩ : Q) := by
  apply stepStar_trans bootstrap
  have h0 : (⟨2, 0, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 4, 0, 0⟩ := by
    have h := macroBodd 0 0; norm_num at h; exact h
  have h1 : (⟨1, 0, 4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6, 0, 10, 0, 0⟩ := by
    have h := macroBeven 0 2; norm_num at h; exact h
  have h2 : (⟨6, 0, 10, 0, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 14, 0, 0⟩ := by
    have h := macroA2 1 0; norm_num at h; exact h
  have h3 : (⟨1, 0, 14, 0, 0⟩ : Q) [fm]⊢⁺ ⟨16, 0, 30, 0, 0⟩ := by
    have h := macroBeven 0 7; norm_num at h; exact h
  have h4 : (⟨16, 0, 30, 0, 0⟩ : Q) [fm]⊢⁺ ⟨7, 0, 42, 0, 0⟩ := by
    have h := macroA0 5 4; norm_num at h; exact h
  have h5 : (⟨7, 0, 42, 0, 0⟩ : Q) [fm]⊢⁺ ⟨26, 0, 74, 0, 0⟩ := by
    have h := macroBeven 3 12; norm_num at h; exact h
  have h6 : (⟨26, 0, 74, 0, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 100, 0, 0⟩ := by
    have h := macroBodd 12 0; norm_num at h; exact h
  have h7 : (⟨1, 0, 100, 0, 0⟩ : Q) [fm]⊢⁺ ⟨102, 0, 202, 0, 0⟩ := by
    have h := macroBeven 0 50; norm_num at h; exact h
  have h8 : (⟨102, 0, 202, 0, 0⟩ : Q) [fm]⊢⁺ ⟨33, 0, 270, 0, 0⟩ := by
    have h := macroA2 33 32; norm_num at h; exact h
  have h9 : (⟨33, 0, 270, 0, 0⟩ : Q) [fm]⊢⁺ ⟨176, 0, 478, 0, 0⟩ := by
    have h := macroBeven 16 87; norm_num at h; exact h
  exact stepPlus_stepStar (stepPlus_trans h0 (stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans h5 (stepPlus_trans h6 (stepPlus_trans h7 (stepPlus_trans h8 (h9))))))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts entry
  exact progress_nonhalt (fm := fm) Inv invStep
    ⟨478, 176, by omega, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩

end Sz23_694_unofficial_470
