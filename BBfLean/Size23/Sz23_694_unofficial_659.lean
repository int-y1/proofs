import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #659: [9/35, 1/90, 55/3, 2/5, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
-1 -2 -1  0  0
 0 -1  1  0  1
 1  0 -1  0  0
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).

## Relationship to #590 / #325

This machine is an exact register-relabelling of `Sz23_694_unofficial_590` (and hence
of `Sz23_694_unofficial_325`). The total, priority-preserving permutation `σ` sending
a #590 state `(A,B,C,D,E)` to the #659 state `(D,B,A,C,E)` satisfies
`fm₆₅₉ ∘ σ = σ ∘ fm₅₉₀` as total functions (verified exhaustively), with the rule
order unchanged. Consequently the entire high-level rule set of #590 ports verbatim,
with the register slots permuted by `σ` in every state; only the bootstrap differs,
because `c₀` is not `σ`-invariant. The canonical family `(0,0,0,d,e)` of #590 becomes
`(a,0,0,0,e)` here, so the macro table, the wedge invariant and the entry chain port
slot-for-slot.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying a growing
"size" counter `e` (register `5`) and a carry counter `a` (register `1`). The machine
HALTS iff it ever reaches a canonical state with `a = 0`, because then, after `R5`
drains `e` into register `4`, no rule can fire and the orbit gets stuck.

Every canonical state `(a, 0, 0, 0, e)` maps to the next by a clean macro-step, giving
the exact piecewise-affine map on `(a, e)` (with `a` playing the carry role):

* if `e ≥ 3a-3`  (regime 1): `(a,e) ↦ (e-3a+4, 2e-2a+3)`   (`e` roughly doubles);
* if `e < 3a-4`  (regime 2), dispatched on `e mod 3` with `q = e/3`:
  - `e = 3q`   : `(a,e) ↦ (a-q,    4q+1)`;
  - `e = 3q+1` : `(a,e) ↦ (a-q+1,  4q+3)`;
  - `e = 3q+2` : `(a,e) ↦ (a-q-2,  4q+3)`   (`e` grows by a factor ≈ 4/3).

These branches cover every canonical state `(a ≥ 1, e ≥ 1)` except the single family
`e = 3a-4`, which is exactly the set of states mapping to `a = 0` (i.e. halting).

## Why it never halts: an attracting ratio

The counter `a` looks like a Collatz-style `±` walk, but the *ratio* `ρ = a/e` is not.
On `ρ` the two regimes act (to leading order) as

* regime 1 (`ρ ≲ 1/3`): `ρ ↦ (1-3ρ)/(2-2ρ)`
* regime 2 (`ρ ≳ 1/3`): `ρ ↦ (3ρ-1)/4`

Regime 2 maps `(1/3, 1/2]` into `(0, 1/8]` and regime 1 maps `[0, 1/3]` into `[1/4, 1/2]`,
so the two regimes **strictly alternate**, and the composite `ρ ↦ (7-9ρ)/(10-6ρ)` has
the *attracting* fixed point `ρ* = (19-√193)/12 ≈ 0.4256297` (derivative
`-48/(10-6ρ*)² ≈ -0.866`). The orbit is therefore pinned into a wedge around the
2-cycle `{ρ*, (3ρ*-1)/4} ≈ {0.4256297, 0.0692223}`, which is bounded away from the
halt line `ρ → 1/3`; the safety margin `a - e/3` stays at `≈ 0.0923·e` forever rather
than random-walking to `0`.

Made exact, the region

* **regime-2 window** `7e ≤ 20a ∧ 2a ≤ e`      (`0.35 ≤ a/e ≤ 0.5`)
* **regime-1 window** `e ≤ 200a ∧ 100a ≤ 13e`  (`0.005 ≤ a/e ≤ 0.13`)

together with the size floor `320 ≤ e` is closed under the macro table (`invStep`).
Each window forces its own regime, so the alternation is a *consequence* of the
invariant rather than an assumption. In particular the regime-2 bound `7e ≤ 20a`
gives `a ≥ q + e/20`, which with `e ≥ 320` is comfortably past every branch threshold
(`a ≥ q+2` for `e ≡ 0, 1`, and `a ≥ q+3` for `e ≡ 2`); the last of these is exactly
what the halting family `e = 3a-4` violates. Meanwhile the regime-1 bound
`100a ≤ 13e` keeps `3a - 3 ≤ e`, so regime 1 always applies there. Hence the halt
case never arises. (The size floor is not restrictive: the orbit clears it after
eleven macro-steps, and `entry` chains those eleven directly.)

## Proof layout

* `swap5`, `chain13`, `open2`, `phase3chain`, `drainR3`, `drainR4` — the reusable
  phase lemmas (`R5` drain of `e`; the `R1,R3` interleave; the interdependent `R2,R3`
  drain; the two tail drains).
* `macroR1` / `macroR2_0` / `macroR2_1` / `macroR2_2` — the complete canonical →
  canonical transition table (regime 1, and regime 2 for `e ≡ 0, 1, 2 (mod 3)`).
* `Inv`, `invStep` — the wedge invariant and its preservation; every branch closes
  by `omega`.
* `bootstrap` : `c₀ ⊢* (1,0,0,0,1)`; `entry` : eleven macro-steps on to
  `(176,0,0,0,479)`, the first canonical state inside the wedge; then
  `progress_nonhalt`.

Author: Claude (phase macros + transition table); Claude Opus 5 (wedge invariant, non-halting proof)
Tokens used: 71367
-/

namespace Sz23_694_unofficial_659

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- `R5` drain: with `b = c = 0`, every unit of `e` is moved into `d`. -/
theorem swap5 : ∀ e c d, (⟨d, 0, 0, c, e⟩ : Q) [fm]⊢* ⟨d, 0, 0, c+e, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) d)
    rw [show (c+1)+e = c+(e+1) from by ring]; finish

/-- `R1,R3` interleave: with `c = 1`, every unit of `d` adds one to `b` and one to `e`. -/
theorem chain13 : ∀ k a c d e, (⟨d, a, 1, c+k, e⟩ : Q) [fm]⊢* ⟨d, a+k, 1, c, e+k⟩ := by
  intro k; induction k with
  | zero =>
    intro a c d e
    rw [show c+0 = c from by ring, show a+0 = a from by ring, show e+0 = e from by ring]
    finish
  | succ k ih =>
    intro a c d e
    step fm; step fm
    apply stepStar_trans (ih (a+1) c d (e+1))
    rw [show (a+1)+k = a+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]; finish

/-- Kick-off: `R6` then `R3` then the `R1,R3` interleave draining `d` into `b`. -/
theorem open2 : ∀ C d, (⟨d+1, 0, 0, C, 0⟩ : Q) [fm]⊢⁺ ⟨d, C, 1, 0, C+1⟩ := by
  intro C d
  step fm; step fm
  have h := chain13 C 0 0 d 1
  simp only [Nat.zero_add] at h
  apply stepStar_trans h
  rw [show 1+C = C+1 from by ring]; finish

/-- `R2,R3` interdependent drain: every unit of `t` removes three from `b`, one from
`a`, and adds one to `e`. -/
theorem phase3chain : ∀ t a D e, (⟨D+t, a+3*t, 1, 0, e⟩ : Q) [fm]⊢* ⟨D, a, 1, 0, e+t⟩ := by
  intro t; induction t with
  | zero =>
    intro a D e
    rw [show a+3*0 = a from by ring, show D+0 = D from by ring, show e+0 = e from by ring]
    finish
  | succ t ih =>
    intro a D e
    rw [show a+3*(t+1) = (a+3*t)+3 from by ring, show D+(t+1) = (D+t)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a D (e+1))
    rw [show (e+1)+t = e+(t+1) from by ring]; finish

/-- `R3` drain: with `a = d = 0`, every unit of `b` moves into `c` and adds one to `e`. -/
theorem drainR3 : ∀ a b f, (⟨0, a, b, 0, f⟩ : Q) [fm]⊢* ⟨0, 0, a+b, 0, f+a⟩ := by
  intro a; induction a with
  | zero => intro b f; rw [show 0+b = b from by ring, show f+0 = f from by ring]; finish
  | succ a ih =>
    intro b f
    step fm
    apply stepStar_trans (ih (b+1) (f+1))
    rw [show a+(b+1) = (a+1)+b from by ring, show (f+1)+a = f+(a+1) from by ring]; finish

/-- `R4` drain: with `b = d = 0`, every unit of `c` moves into `a`. -/
theorem drainR4 : ∀ b d f, (⟨d, 0, b, 0, f⟩ : Q) [fm]⊢* ⟨d+b, 0, 0, 0, f⟩ := by
  intro b; induction b with
  | zero => intro d f; rw [show d+0 = d from by ring]; finish
  | succ b ih =>
    intro d f
    step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show (d+1)+b = d+(b+1) from by ring]; finish

/-- Regime 1 macro (`e = g+3D ≥ 3(a-1)`): `(D+1,0,0,0,g+3D) ⊢⁺ (g+1,0,0,0,2g+4D+1)`. -/
theorem macroR1 : ∀ D g, (⟨D+1, 0, 0, 0, g+3*D⟩ : Q) [fm]⊢⁺ ⟨g+1, 0, 0, 0, 2*g+4*D+1⟩ := by
  intro D g
  apply stepStar_stepPlus_stepPlus (swap5 (g+3*D) 0 (D+1))
  simp only [Nat.zero_add]
  apply stepPlus_stepStar_stepPlus (open2 (g+3*D) D)
  have h := phase3chain D g 0 ((g+3*D)+1)
  simp only [Nat.zero_add] at h
  apply stepStar_trans h
  apply stepStar_trans (drainR3 g 1 ((g+3*D)+1+D))
  apply stepStar_trans (drainR4 (g+1) 0 (((g+3*D)+1+D)+g))
  simp only [Nat.zero_add]
  rw [show ((g+3*D)+1+D)+g = 2*g+4*D+1 from by ring]; finish

/-- Regime 2, `e ≡ 0 (mod 3)` (`e = 3q`): `(q+h+2,0,0,0,3q) ⊢⁺ (h+2,0,0,0,4q+1)`. -/
theorem macroR2_0 : ∀ q h, (⟨(h+1)+q+1, 0, 0, 0, 3*q⟩ : Q) [fm]⊢⁺ ⟨h+2, 0, 0, 0, 4*q+1⟩ := by
  intro q h
  apply stepStar_stepPlus_stepPlus (swap5 (3*q) 0 ((h+1)+q+1))
  simp only [Nat.zero_add]
  apply stepPlus_stepStar_stepPlus (open2 (3*q) ((h+1)+q))
  have h1 := phase3chain q 0 (h+1) ((3*q)+1)
  simp only [Nat.zero_add] at h1
  apply stepStar_trans h1
  apply stepStar_trans (drainR4 1 (h+1) ((3*q)+1+q))
  rw [show (h+1)+1 = h+2 from by ring, show (3*q)+1+q = 4*q+1 from by ring]; finish

/-- Regime 2, `e ≡ 1 (mod 3)` (`e = 3q+1`): `(q+h+2,0,0,0,3q+1) ⊢⁺ (h+3,0,0,0,4q+3)`. -/
theorem macroR2_1 : ∀ q h, (⟨(h+1)+q+1, 0, 0, 0, 1+3*q⟩ : Q) [fm]⊢⁺ ⟨h+3, 0, 0, 0, 4*q+3⟩ := by
  intro q h
  apply stepStar_stepPlus_stepPlus (swap5 (1+3*q) 0 ((h+1)+q+1))
  simp only [Nat.zero_add]
  apply stepPlus_stepStar_stepPlus (open2 (1+3*q) ((h+1)+q))
  have h1 := phase3chain q 1 (h+1) ((1+3*q)+1)
  apply stepStar_trans h1
  step fm
  apply stepStar_trans (drainR4 2 (h+1) ((1+3*q)+1+q+1))
  rw [show (h+1)+2 = h+3 from by ring, show (1+3*q)+1+q+1 = 4*q+3 from by ring]; finish

/-- Regime 2, `e ≡ 2 (mod 3)` (`e = 3q+2`): `(q+h+3,0,0,0,3q+2) ⊢⁺ (h+1,0,0,0,4q+3)`. -/
theorem macroR2_2 : ∀ q h, (⟨(h+2)+q+1, 0, 0, 0, 2+3*q⟩ : Q) [fm]⊢⁺ ⟨h+1, 0, 0, 0, 4*q+3⟩ := by
  intro q h
  apply stepStar_stepPlus_stepPlus (swap5 (2+3*q) 0 ((h+2)+q+1))
  simp only [Nat.zero_add]
  apply stepPlus_stepStar_stepPlus (open2 (2+3*q) ((h+2)+q))
  have h1 := phase3chain q 2 (h+2) ((2+3*q)+1)
  apply stepStar_trans h1
  step fm
  rw [show (2+3*q)+1+q = 4*q+3 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(1,0,0,0,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨1, 0, 0, 0, 1⟩ : Q) := by
  execute fm 3

/-!
### A non-halting invariant

Write a canonical state as `(a,0,0,0,e)`. The macro map on the ratio `ρ = a/e` is
`ρ ↦ (1−3ρ)/(2−2ρ)` in regime 1 (`e ≥ 3a−3`) and `ρ ↦ (3ρ−1)/4` in regime 2, so the
composite `ρ ↦ (7−9ρ)/(10−6ρ)` has the **attracting** fixed point
`ρ* = (19−√193)/12 ≈ 0.4256297` (derivative `−48/(10−6ρ*)² ≈ −0.866`). The orbit
therefore alternates strictly between the two regimes and is pinned into a wedge
around the 2-cycle `{ρ*, (3ρ*−1)/4}`, which is bounded away from the halt line
`ρ = 1/3`.

Concretely, the region

* **regime-2 window** `7e ≤ 20a ∧ 2a ≤ e`     (`0.35 ≤ a/e ≤ 0.5`)
* **regime-1 window** `e ≤ 200a ∧ 100a ≤ 13e` (`0.005 ≤ a/e ≤ 0.13`)

together with `320 ≤ e` is closed under the macro table, and each window forces its
own regime, so the alternation is a consequence rather than an assumption. The
regime-2 lower bound `7e ≤ 20a` gives `a ≥ q+3` in the dangerous `e ≡ 2 (mod 3)`
branch, which is exactly the condition the halting family `e = 3a−4` violates.
Hence the machine never halts.
-/

/-- The invariant wedge. -/
def Inv : Q → Prop := fun q ↦ ∃ a e : ℕ, 320 ≤ e ∧
  ((7*e ≤ 20*a ∧ 2*a ≤ e) ∨ (e ≤ 200*a ∧ 100*a ≤ 13*e)) ∧ q = (⟨a, 0, 0, 0, e⟩ : Q)

/-- The wedge is closed under the macro table. -/
theorem invStep : ∀ q, Inv q → ∃ q', Inv q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨a, e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩
  · -- regime 2: `7e ≤ 20a` puts the state below `e = 3a−4`; dispatch on `e mod 3`
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ e = 3*k + r := ⟨e/3, e%3, by omega, by omega⟩
    rcases r with _ | _ | _ | r
    · obtain ⟨h, rfl⟩ : ∃ h, a = (h+1)+k+1 := ⟨a-k-2, by omega⟩
      refine ⟨_, ⟨h+2, 4*k+1, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      have hm := macroR2_0 k h; rwa [show 3*k+0 = 3*k from by ring]
    · obtain ⟨h, rfl⟩ : ∃ h, a = (h+1)+k+1 := ⟨a-k-2, by omega⟩
      refine ⟨_, ⟨h+3, 4*k+3, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      have hm := macroR2_1 k h; rwa [show 3*k+1 = 1+3*k from by ring]
    · obtain ⟨h, rfl⟩ : ∃ h, a = (h+2)+k+1 := ⟨a-k-3, by omega⟩
      refine ⟨_, ⟨h+1, 4*k+3, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      have hm := macroR2_2 k h; rwa [show 3*k+2 = 2+3*k from by ring]
    · omega
  · -- regime 1: `100a ≤ 13e` puts the state at or above `e = 3a−3`
    obtain ⟨D, rfl⟩ : ∃ D, a = D+1 := ⟨a-1, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, e = g + 3*D := ⟨e-3*D, by omega⟩
    subst hg
    exact ⟨_, ⟨g+1, 2*g+4*D+1, by omega, Or.inl ⟨by omega, by omega⟩, rfl⟩, macroR1 D g⟩

/-- The orbit reaches the wedge after eleven macro-steps. -/
theorem entry : c₀ [fm]⊢* (⟨176, 0, 0, 0, 479⟩ : Q) := by
  apply stepStar_trans bootstrap
  have h0 : (⟨1, 0, 0, 0, 1⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 0, 3⟩ := by
    have h := macroR1 0 1; norm_num at h; exact h
  have h1 : (⟨2, 0, 0, 0, 3⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 0, 5⟩ := by
    have h := macroR1 1 0; norm_num at h; exact h
  have h2 : (⟨1, 0, 0, 0, 5⟩ : Q) [fm]⊢⁺ ⟨6, 0, 0, 0, 11⟩ := by
    have h := macroR1 0 5; norm_num at h; exact h
  have h3 : (⟨6, 0, 0, 0, 11⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 0, 15⟩ := by
    have h := macroR2_2 3 0; norm_num at h; exact h
  have h4 : (⟨1, 0, 0, 0, 15⟩ : Q) [fm]⊢⁺ ⟨16, 0, 0, 0, 31⟩ := by
    have h := macroR1 0 15; norm_num at h; exact h
  have h5 : (⟨16, 0, 0, 0, 31⟩ : Q) [fm]⊢⁺ ⟨7, 0, 0, 0, 43⟩ := by
    have h := macroR2_1 10 4; norm_num at h; exact h
  have h6 : (⟨7, 0, 0, 0, 43⟩ : Q) [fm]⊢⁺ ⟨26, 0, 0, 0, 75⟩ := by
    have h := macroR1 6 25; norm_num at h; exact h
  have h7 : (⟨26, 0, 0, 0, 75⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 0, 101⟩ := by
    have h := macroR1 25 0; norm_num at h; exact h
  have h8 : (⟨1, 0, 0, 0, 101⟩ : Q) [fm]⊢⁺ ⟨102, 0, 0, 0, 203⟩ := by
    have h := macroR1 0 101; norm_num at h; exact h
  have h9 : (⟨102, 0, 0, 0, 203⟩ : Q) [fm]⊢⁺ ⟨33, 0, 0, 0, 271⟩ := by
    have h := macroR2_2 67 32; norm_num at h; exact h
  have h10 : (⟨33, 0, 0, 0, 271⟩ : Q) [fm]⊢⁺ ⟨176, 0, 0, 0, 479⟩ := by
    have h := macroR1 32 175; norm_num at h; exact h
  exact stepPlus_stepStar (stepPlus_trans h0 (stepPlus_trans h1 (stepPlus_trans h2
    (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans h5 (stepPlus_trans h6
    (stepPlus_trans h7 (stepPlus_trans h8 (stepPlus_trans h9 (h10)))))))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts entry
  exact progress_nonhalt (fm := fm) Inv invStep ⟨176, 479, by omega, Or.inl ⟨by omega, by omega⟩, rfl⟩



end Sz23_694_unofficial_659
