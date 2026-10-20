import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #601: [9/10, 1/42, 22/3, 49/2, 5/11, 3/7]

Vector representation:
```
-1  2 -1  0  0
-1 -1  0 -1  0
 1 -1  0  0  1
-1  0  0  2  0
 0  0  1  0 -1
 0  1  0 -1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)`: a counter
`d ≥ 1` together with an exponentially growing "size" `e`. Every canonical state
maps to the next canonical state by a clean, piecewise-affine macro-step selected
by the parity of `e` and by whether `d` is "large" (≥ e/2) or "small":

* even/large : `(0,0,0, m+t+1, 2m)   ⊢⁺ (0,0,0, t+2,      3m+1)`      (`macroEven`)
* odd/large  : `(0,0,0, m+t+2, 2m+1) ⊢⁺ (0,0,0, t,        3m+2)`      (`macroOdd`)
* small      : `(0,0,0, D+1,   2D+s) ⊢⁺ (0,0,0, 2s+2,     3D+2s+1)`   (`macroSmall`)

These three rules **cover every canonical state** `(0,0,0,d,e)` with `d ≥ 1`: for
`e = 2m` the even rule handles `d ≥ m+1` and the small rule handles `d ≤ m+1`; for
`e = 2m+1` the odd rule handles `d ≥ m+2` and the small rule handles `d ≤ m+1`. So
they simulate the machine canonical-to-canonical for arbitrarily long. `e` is
transformed by a "multiply-by-≈3/2 (or ×2 in the small regime) odometer" and grows
without bound, while the counter `d` performs a Collatz-like walk. The machine
HALTS iff a canonical state ever produces `d' = 0`, which can only happen via the
odd rule with `t = 0`, i.e. iff the orbit ever reaches an odd-`e` state with
`d = (e+3)/2` exactly.

## Why it is a Cryptid

The even and small rules always output `d' ≥ 2`, so the only halting opportunity is
the odd rule landing exactly on `d = (e+3)/2`; whether the orbit ever hits that
exact value is governed by the digit distribution of an exponentially growing
Collatz-like orbit, with no elementary invariant.

Two standard attacks are ruled out, not merely unfound.

* *No modular obstruction.* The reachable residue closure of `(d, e)` mod `N`
  (with `e` tracked mod `2N`) always meets the halt line `2d ≡ e+3`, for every
  `N = 2, …, 48`.
* *No attracting-ratio wedge.* This is the method that cracked the other race
  machines (`#122/#125/#126/#306/#604/#644`, `#215/#367/#471`, `#214/#368/#470`,
  `#325/#590/#659`): there the halt line sat at a ratio the orbit is exponentially
  repelled from. Here halting requires the ratio `r = (e-2d)/e` to be exactly
  `-3/e`, i.e. `r → 0⁻`, and the empirical invariant density of `r` is smooth and
  *positive* at `0` (`P(-ε < r < 0) ≈ 0.36·ε` measured for `ε = 10⁻¹ … 10⁻⁴`).
  There is no gap around the halt line for a wedge to exploit. The ratio map is
  `r ↦ (3-7r)/(3+r)` for `r ≥ 0` (expanding, factor ≈2.2 at its fixed point
  `√28 - 5`) and `r ↦ 1 + 2r/3` for `r < 0`; the orbit is genuinely chaotic.

Empirically the machine does not halt: a raw simulation runs `6·10⁶` steps without
halting, and iterating the macro map for `3.1·10⁶` canonical steps (during which `e`
grows past `684000` decimal digits) never produces `d = 0`. The counter `e` grows at
`log₁₀ e_n = 0.22031·n`, i.e. by a factor `λ ≈ 1.6607` per macro-step; the regimes
fire at `S 56% / E 25% / O 19%`. Modelling the exact hit as uniform gives
`P ≈ 1/(3 e_n)` per step, which calibrates to within a factor ≈2 against the
observed near-miss counts. Summed over all `n` that is `≈ 0.66` expected hits — but
essentially all of it sits in the first ~15 macro-steps (every state with
`|e - 2d| < 1000` occurs at `n ≤ 13`, and every state with `|e - 2d| < 10⁶` occurs at
`n ≤ 29`; the closest approaches ever made are `e - 2d = -4, -5, -7, -11, -12`, all in
the opening). Past that window the residual is `≈ 0.53/e_n`, i.e. `~10⁻⁶⁸⁴⁰⁰⁰` after
the simulated prefix. A rigorous proof
would require controlling the orbit's digit distribution, which is intractable, so
it is treated as a Cryptid.

## What is proven

The lemmas below cover EVERY canonical state, so the only thing left unproven is the
single global positivity invariant (the counter `d` stays positive forever) — and
that is now isolated as an explicit *equivalence*, not merely an implication.

* `bootstrap` : `c₀ ⊢* (0,0,0,2,0)`, the first canonical state.
* `macroEven` / `macroOdd` / `macroSmall` : the complete canonical → next-canonical
  transition table.
* `M` / `orbit` : the macro table packaged as one total map `ℕ × ℕ → ℕ × ℕ` and its
  orbit from `(2,0)`; `macroStep` proves `M` correct against `fm` in one lemma.
* `deadEnd` : a canonical state with `d = 0` really does halt.
* `nonhalt_iff` : **`¬halts fm c₀ ↔ ∀ n, ¬Fatal (orbit n)`**, where
  `Fatal (d,e) := 2*d = e+3`. Both directions. So the Fractran question is
  *equivalent* to a two-integer recurrence never satisfying one linear equation.
  (`2d = e+3` forces `e` odd, so the parity side condition is automatic.)
* `small_not_fatal_two_later` / `orbit_small_not_fatal` : the one elementary piece of
  the invariant — `macroSmall` never fires two macro-steps before a fatal state.
  Since `macroSmall` fires at ≈56% of steps, this discharges the `nonhalt_iff`
  obligation at ≈56% of all indices. It is sharp: at every other offset before a
  fatal state all three rules do occur.
* `fatal_free_1000` : a kernel-checked (`decide`) verified prefix of 1000 macro-steps.

The macro-steps are assembled from the reusable phase lemmas `drainE` (the `R5`
register-transfer drain of `e` into `c`), `phaseB` (the `R6` then `R3,R1` chain that
moves `c` back into `b` and `e`), `pairR3R2` (the `R3,R2` drain super-round) and
`partD1`/`partD2` (the `R3` / `R4` register-transfer tails).

Author: Claude Opus 4.8 (macro table), Claude Opus 5 (`M`, `nonhalt_iff`,
`small_not_fatal_two_later`, `fatal_free_1000`, Cryptid analysis)
-/

namespace Sz23_694_unofficial_601

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,0)` via a single `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 0⟩ : Q) := by
  execute fm 1

/-- `R3` with `c = d = 0` and a symbolic `a` (needs a case split on `a`). -/
theorem stepR3D : ∀ a b E, (⟨a, b+1, 0, 0, E⟩ : Q) [fm]⊢ ⟨a+1, b, 0, 0, E+1⟩ := by
  intro a b E; rcases a with _ | a <;> rfl

/-- `R4` with `b = c = 0`. -/
theorem stepR4 : ∀ a d E, (⟨a+1, 0, 0, d, E⟩ : Q) [fm]⊢ ⟨a, 0, 0, d+2, E⟩ := by
  intro a d E; rcases a with _ | a <;> rcases d with _ | d <;> rfl

/-- Register-transfer drain (`R5` repeated): move register `e` into `c`. -/
theorem drainE : ∀ E d, (⟨0, 0, 0, d, E⟩ : Q) [fm]⊢* ⟨0, 0, E, d, 0⟩ := by
  have gen : ∀ E c d, (⟨0, 0, c, d, E⟩ : Q) [fm]⊢* ⟨0, 0, c+E, d, 0⟩ := by
    intro E; induction E with
    | zero => intro c d; rw [show c+0 = c from by ring]; finish
    | succ E ih =>
      intro c d
      step fm
      apply stepStar_trans (ih (c+1) d)
      rw [show (c+1)+E = c+(E+1) from by ring]; finish
  intro E d
  have h := gen E 0 d
  rwa [show (0:ℕ)+E = E from by ring] at h

/-- `R3,R1` chain: with `a = 0`, every unit of register `c` is moved into `b` and
`e` while `a` returns to `0`. -/
theorem chainR3R1 : ∀ c b D E, (⟨0, b+1, c, D, E⟩ : Q) [fm]⊢* ⟨0, b+1+c, 0, D, E+c⟩ := by
  intro c; induction c with
  | zero => intro b D E; rw [show b+1+0 = b+1 from by ring, show E+0 = E from by ring]; finish
  | succ c ih =>
    intro b D E
    step fm; step fm
    apply stepStar_trans (ih (b+1) D (E+1))
    rw [show (b+1)+1+c = b+1+(c+1) from by ring, show (E+1)+c = E+(c+1) from by ring]; finish

/-- Phase B (`R6` then the `R3,R1` chain): from `(0,0,c,D+1,0)` move `c` into `b`
and `e`, leaving `(0,1+c,0,D,c)`. -/
theorem phaseB : ∀ c D, (⟨0, 0, c, D+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1+c, 0, D, c⟩ := by
  intro c D
  step fm
  apply stepStar_trans (chainR3R1 c 0 D 0)
  rw [show 0+1+c = 1+c from by ring, show (0:ℕ)+c = c from by ring]; finish

/-- Drain super-round (`R3,R2` repeated): each round removes `2` from `b` and `1`
from the `d` register while adding `1` to `e`. -/
theorem pairR3R2 : ∀ k b D E, (⟨0, b+2*k, 0, D+k, E⟩ : Q) [fm]⊢* ⟨0, b, 0, D, E+k⟩ := by
  intro k; induction k with
  | zero =>
    intro b D E
    rw [show b+2*0 = b from by ring, show D+0 = D from by ring, show E+0 = E from by ring]; finish
  | succ k ih =>
    intro b D E
    rw [show b+2*(k+1) = (b+2*k)+2 from by ring, show D+(k+1) = (D+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih b D (E+1))
    rw [show (E+1)+k = E+(k+1) from by ring]; finish

/-- The `R3,R2` drain super-round with the `d` register drained fully to `0`. -/
theorem pairDrain : ∀ k b E, (⟨0, b+2*k, 0, k, E⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, E+k⟩ := by
  intro k; induction k with
  | zero => intro b E; rw [show b+2*0 = b from by ring, show E+0 = E from by ring]; finish
  | succ k ih =>
    intro b E
    rw [show b+2*(k+1) = (b+2*k)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih b (E+1))
    rw [show (E+1)+k = E+(k+1) from by ring]; finish

/-- Register-transfer tail (`R3` repeated with `c = d = 0`): move register `b`
into `a` and `e`. -/
theorem partD1 : ∀ b a E, (⟨a, b, 0, 0, E⟩ : Q) [fm]⊢* ⟨a+b, 0, 0, 0, E+b⟩ := by
  intro b; induction b with
  | zero => intro a E; rw [show a+0 = a from by ring, show E+0 = E from by ring]; finish
  | succ b ih =>
    intro a E
    apply stepStar_trans (step_stepStar (stepR3D a b E))
    apply stepStar_trans (ih (a+1) (E+1))
    rw [show (a+1)+b = a+(b+1) from by ring, show (E+1)+b = E+(b+1) from by ring]; finish

/-- Register-transfer tail (`R4` repeated with `b = c = 0`): move register `a`
into `d` (two per unit). -/
theorem partD2 : ∀ a d E, (⟨a, 0, 0, d, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2*a, E⟩ := by
  intro a; induction a with
  | zero => intro d E; rw [show d+2*0 = d from by ring]; finish
  | succ a ih =>
    intro d E
    apply stepStar_trans (step_stepStar (stepR4 a d E))
    apply stepStar_trans (ih (d+2) E)
    rw [show (d+2)+2*a = d+2*(a+1) from by ring]; finish

/-- Macro-step, even/large regime: `(0,0,0,m+t+1,2m) ⊢⁺ (0,0,0,t+2,3m+1)`. -/
theorem macroEven : ∀ m t, (⟨0, 0, 0, m+t+1, 2*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, t+2, 3*m+1⟩ := by
  intro m t
  apply stepStar_stepPlus_stepPlus (drainE (2*m) (m+t+1))
  apply stepPlus_stepStar_stepPlus (phaseB (2*m) (m+t))
  rw [show m+t = t+m from by ring]
  apply stepStar_trans (pairR3R2 m 1 t (2*m))
  rw [show 2*m+m = 3*m from by ring]
  step fm
  apply stepStar_trans (partD2 1 t (3*m+1))
  rw [show t+2*1 = t+2 from by ring]; finish

/-- Macro-step, odd/large regime: `(0,0,0,m+t+2,2m+1) ⊢⁺ (0,0,0,t,3m+2)`. -/
theorem macroOdd : ∀ m t, (⟨0, 0, 0, m+t+2, 2*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, t, 3*m+2⟩ := by
  intro m t
  apply stepStar_stepPlus_stepPlus (drainE (2*m+1) (m+t+2))
  apply stepPlus_stepStar_stepPlus (phaseB (2*m+1) (m+t+1))
  rw [show m+t+1 = t+(m+1) from by ring, show 1+(2*m+1) = 0+2*(m+1) from by ring]
  apply stepStar_trans (pairR3R2 (m+1) 0 t (2*m+1))
  rw [show (2*m+1)+(m+1) = 3*m+2 from by ring]; finish

/-- Macro-step, small regime: `(0,0,0,D+1,2D+s) ⊢⁺ (0,0,0,2s+2,3D+2s+1)`. -/
theorem macroSmall : ∀ D s, (⟨0, 0, 0, D+1, 2*D+s⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*s+2, 3*D+2*s+1⟩ := by
  intro D s
  apply stepStar_stepPlus_stepPlus (drainE (2*D+s) (D+1))
  apply stepPlus_stepStar_stepPlus (phaseB (2*D+s) D)
  rw [show 1+(2*D+s) = (s+1)+2*D from by ring]
  apply stepStar_trans (pairDrain D (s+1) (2*D+s))
  apply stepStar_trans (partD1 (s+1) 0 ((2*D+s)+D))
  rw [show (0:ℕ)+(s+1) = s+1 from by ring]
  apply stepStar_trans (partD2 (s+1) 0 (((2*D+s)+D)+(s+1)))
  rw [show (0:ℕ)+2*(s+1) = 2*s+2 from by ring,
     show ((2*D+s)+D)+(s+1) = 3*D+2*s+1 from by ring]; finish

/-!
## The macro map as a total function, and an exact halting criterion

The three macro-rules above are packaged into a single total map `M : ℕ × ℕ → ℕ × ℕ`
on the canonical pair `(d, e)`, with the dead configuration `d = 0` made absorbing.
`orbit n = M^[n] (2, 0)` is then the macro orbit of `c₀`, and `nonhalt_iff` says

  `¬halts fm c₀  ↔  ∀ n, 2 * (orbit n).1 ≠ (orbit n).2 + 3`,

i.e. the whole Fractran question is *equivalent* to a two-integer recurrence never
satisfying the single linear equation `2d = e + 3`.  Both directions are proved: `←`
from the macro table via `progress_nonhalt`, `→` because a canonical state with `d = 0`
really is dead (`deadEnd`).  Note `2d = e+3` forces `e` odd, so the parity side
condition of the introduction is automatic.

In the coordinate `u = e - 2d` (over `ℤ`) the map becomes a scalar second-order
recurrence `d' = f(u)`, `u' = 3d + g(u)` whose branch depends on `u` alone —
`u ≥ -2`: `f = 2u+6, g = -2u-10`; `u ≤ -2` even: `f = 1-u/2, g = (5u-2)/2`;
`u ≤ -3` odd: `f = (-u-3)/2, g = (5u+7)/2` — and `Fatal` below is exactly `u = -3`,
the unique zero of `f`.  The orbit starts at `(d, u) = (2, -4)`.
-/

/-- The canonical→canonical macro map, as a total function of the pair `(d, e)`.
The dead configuration `d = 0` is sent to `(0, 0)`, so it is absorbing. -/
def M : ℕ × ℕ → ℕ × ℕ
  | (0, _) => (0, 0)
  | (d+1, e) =>
      if 2 * d + 2 ≤ e + 2 then (2 * e + 6 - (4 * d + 4), 2 * e + 2 - (d + 1))
      else if e % 2 = 0 then (d + 2 - e / 2, 3 * (e / 2) + 1)
      else (d - 1 - e / 2, 3 * (e / 2) + 2)

theorem M_eq (d e : ℕ) : M (d+1, e) =
    (if 2 * d + 2 ≤ e + 2 then (2 * e + 6 - (4 * d + 4), 2 * e + 2 - (d + 1))
     else if e % 2 = 0 then (d + 2 - e / 2, 3 * (e / 2) + 1)
     else (d - 1 - e / 2, 3 * (e / 2) + 2)) := rfl

/-- `M` on the small regime agrees with `macroSmall`. -/
theorem M_small (D s : ℕ) : M (D+1, 2*D+s) = (2*s+2, 3*D+2*s+1) := by
  rw [M_eq, ite_eq_left (by omega)]; simp only [Prod.mk.injEq]; omega

/-- `M` on the even/large regime agrees with `macroEven`. -/
theorem M_evenLarge (m t : ℕ) : M (m+t+2, 2*m) = (t+3, 3*m+1) := by
  rw [show m+t+2 = (m+t+1)+1 from by omega, M_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [Prod.mk.injEq]; omega

/-- `M` on the odd/large regime agrees with `macroOdd`. -/
theorem M_oddLarge (m t : ℕ) : M (m+t+2, 2*m+1) = (t, 3*m+2) := by
  rw [show m+t+2 = (m+t+1)+1 from by omega, M_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [Prod.mk.injEq]; omega

/-- The counter dies on exactly one line: `2d = e+3` (which forces `e` odd). -/
theorem M_fst_eq_zero' (d e : ℕ) : (M (d+1, e)).1 = 0 ↔ 2 * (d+1) = e + 3 := by
  rw [M_eq]; split_ifs with h₁ h₂ <;> simp only [] <;> omega

theorem M_fst_eq_zero (p : ℕ × ℕ) : (M p).1 = 0 ↔ (p.1 = 0 ∨ 2 * p.1 = p.2 + 3) := by
  obtain ⟨d, e⟩ := p
  cases d with
  | zero => simp [M]
  | succ d => simpa using M_fst_eq_zero' d e

/-- The canonical state `(0,0,0,d,e)` as an element of `Q`. -/
def canon (p : ℕ × ℕ) : Q := ⟨0, 0, 0, p.1, p.2⟩

/-- The macro orbit of the first canonical state `(0,0,0,2,0)`. -/
def orbit (n : ℕ) : ℕ × ℕ := M^[n] (2, 0)

theorem orbit_zero : orbit 0 = (2, 0) := rfl

theorem orbit_succ (n : ℕ) : orbit (n+1) = M (orbit n) :=
  Function.iterate_succ_apply' M n (2, 0)

/-- **The complete macro table**, as one lemma: every canonical state with a positive
counter reaches the next canonical state prescribed by `M`. -/
theorem macroStep (d e : ℕ) :
    (⟨0, 0, 0, d+1, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, (M (d+1, e)).1, (M (d+1, e)).2⟩ := by
  by_cases hS : 2 * d + 2 ≤ e + 2
  · obtain ⟨s, rfl⟩ : ∃ s, e = 2*d + s := ⟨e - 2*d, by omega⟩
    rw [M_small]
    exact macroSmall d s
  · obtain ⟨m, hm | hm⟩ : ∃ m, e = 2*m ∨ e = 2*m+1 := ⟨e/2, by omega⟩
    · subst hm
      obtain ⟨t, rfl⟩ : ∃ t, d = m+t+1 := ⟨d-m-1, by omega⟩
      rw [show m+t+1+1 = m+t+2 from by omega, M_evenLarge]
      have h := macroEven m (t+1)
      rw [show m+(t+1)+1 = m+t+2 from by omega, show t+1+2 = t+3 from by omega] at h
      exact h
    · subst hm
      obtain ⟨t, rfl⟩ : ∃ t, d = m+t+1 := ⟨d-m-1, by omega⟩
      rw [show m+t+1+1 = m+t+2 from by omega, M_oddLarge]
      exact macroOdd m t

theorem canon_step (p : ℕ × ℕ) (h : p.1 ≠ 0) : (canon p) [fm]⊢⁺ (canon (M p)) := by
  obtain ⟨d, e⟩ := p
  have hd : d ≠ 0 := h
  obtain ⟨d, rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  exact macroStep d e

/-- A canonical state with a dead counter really is a dead end: it drains `e` into `c`
and then no rule applies. -/
theorem deadEnd (E : ℕ) : halts fm (⟨0, 0, 0, 0, E⟩ : Q) :=
  stepStar_halts (drainE E 0) (halted_halts (by rcases E with _ | E <;> rfl))

/-- If the counter never dies, the machine never halts. -/
theorem nonhalt_of_orbit (h : ∀ n, (orbit n).1 ≠ 0) : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 0⟩ : Q)) bootstrap
  refine progress_nonhalt (fun q ↦ ∃ n, q = canon (orbit n)) ?_ ⟨0, rfl⟩
  rintro q ⟨n, rfl⟩
  exact ⟨canon (orbit (n+1)), ⟨n+1, rfl⟩, by rw [orbit_succ]; exact canon_step _ (h n)⟩

/-- As long as the counter has not died, `c₀` really does reach the `n`-th canonical
state of the macro orbit. -/
theorem reaches (n : ℕ) (h : ∀ k, k < n → (orbit k).1 ≠ 0) :
    c₀ [fm]⊢* (canon (orbit n)) := by
  induction n with
  | zero => exact bootstrap
  | succ n ih =>
    refine stepStar_trans (ih fun k hk ↦ h k (by omega)) ?_
    rw [orbit_succ]
    exact stepPlus_stepStar (canon_step _ (h n (by omega)))

/-- If the counter ever dies, the machine halts. -/
theorem halts_of_orbit (h : ∃ n, (orbit n).1 = 0) : halts fm c₀ := by
  have h0 : (orbit (Nat.find h)).1 = 0 := Nat.find_spec h
  refine stepStar_halts (reaches (Nat.find h) (fun k hk ↦ Nat.find_min h hk)) ?_
  rw [show canon (orbit (Nat.find h)) = (⟨0, 0, 0, 0, (orbit (Nat.find h)).2⟩ : Q) from by
    simp only [canon, h0]; rfl]
  exact deadEnd _

/-- A canonical state is **fatal** when the very next macro-step kills the counter.
By `M_fst_eq_zero` this is the single linear equation `2d = e+3`. -/
def Fatal (p : ℕ × ℕ) : Prop := 2 * p.1 = p.2 + 3

theorem fatal_iff (p : ℕ × ℕ) (h : p.1 ≠ 0) : (M p).1 = 0 ↔ Fatal p := by
  rw [M_fst_eq_zero]; simp [Fatal, h]

/-- **Halting criterion.**  The Fractran machine fails to halt **iff** the two-integer
recurrence `M`, started at `(2, 0)`, never satisfies `2 * d = e + 3`.  This is an
equivalence, not just an implication: nothing about the machine is left over. -/
theorem nonhalt_iff : ¬halts fm c₀ ↔ ∀ n, ¬ Fatal (orbit n) := by
  have key : (∀ n, (orbit n).1 ≠ 0) ↔ (∀ n, ¬ Fatal (orbit n)) := by
    constructor
    · intro h n hn
      have h1 := h (n+1)
      rw [orbit_succ] at h1
      exact h1 ((M_fst_eq_zero _).2 (Or.inr hn))
    · intro h n
      induction n with
      | zero => simp [orbit_zero]
      | succ n ih =>
        rw [orbit_succ]
        intro hc
        rcases (M_fst_eq_zero _).1 hc with hc | hc
        · exact ih hc
        · exact h n hc
  rw [← key]
  exact ⟨fun h n hn ↦ h (halts_of_orbit ⟨n, hn⟩), nonhalt_of_orbit⟩

/-!
## A rigorous restriction: no `macroSmall` two steps before the fatal step

The following is the one piece of the positivity invariant that *is* elementary.
Writing `u = e - 2d`, a fatal state is `u = -3`; the small rule is `u ≥ -2`.
Imposing `3·f_S(u) + g(u') = -3` on the three possible regimes of `u'` gives
`2u' = 6u + 11` (parity), `15d = 10 - 2u ≤ 14`, and `15d = 1 - 2u ≤ 5` respectively,
each contradicting `d ≥ 1`.  Empirically `macroSmall` fires at ≈56% of all macro-steps,
so this discharges the `nonhalt_iff` obligation at ≈56% of all indices `n`.  It is
sharp: at every *other* offset before a fatal state all three rules do occur. -/
theorem small_not_fatal_two_later (D s : ℕ) : ¬ Fatal (M (M (D+1, 2*D+s))) := by
  rw [M_small, show 2*s+2 = (2*s+1)+1 from by omega, M_eq]
  split_ifs with h₁ h₂ <;> simp only [Fatal] <;> omega

/-- Orbit form of `small_not_fatal_two_later`. -/
theorem orbit_small_not_fatal (n : ℕ) (h₁ : (orbit n).1 ≠ 0)
    (h₂ : 2 * (orbit n).1 ≤ (orbit n).2 + 2) : ¬ Fatal (orbit (n+2)) := by
  rw [show n+2 = n+1+1 from rfl, orbit_succ, orbit_succ]
  revert h₁ h₂
  generalize orbit n = p
  obtain ⟨d, e⟩ := p
  intro h₁ h₂
  have hd : d ≠ 0 := h₁
  have he : 2 * d ≤ e + 2 := h₂
  obtain ⟨D, rfl⟩ : ∃ D, d = D+1 := ⟨d-1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, e = 2*D + s := ⟨e - 2*D, by omega⟩
  exact small_not_fatal_two_later D s

instance instDecidableFatal (p : ℕ × ℕ) : Decidable (Fatal p) := by
  unfold Fatal; infer_instance

set_option maxRecDepth 4000000 in
/-- **Kernel-checked verified prefix.**  The counter survives the first `1000`
macro-steps.  By then `e` has passed `10^220`, and a macro-step costs at least `e`
raw `fm`-steps, so this alone certifies more than `10^220` raw steps — far beyond
what direct simulation of `fm` could reach. -/
theorem fatal_free_1000 : ∀ n < 1000, ¬ Fatal (orbit n) := by decide

end Sz23_694_unofficial_601
