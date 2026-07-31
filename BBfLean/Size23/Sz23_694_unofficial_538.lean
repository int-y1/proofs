import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #538: [7/30, 8/21, 99/2, 5/11, 77/3]

Vector representation:
```
-1 -1 -1  1  0
 3 -1  0 -1  0
-1  2  0  0  1
 0  0  1  0 -1
 0 -1  0  1  1
```

This Fractran program doesn't halt.

## Orbit structure

After a 34-step opening, the orbit settles into the canonical family
`(a, 0, 0, 0, e)`, where the reachable `a` always dominates `e`
(`a ≥ 2·e + 2`). Writing `a = 2·e + 2 + g` for a carry `g`, every canonical state
advances by a clean affine macro `(e, g) ↦ (e + 2, 3·e + 2·g)`, i.e.
`a ↦ 2·a + e + 2` and `e ↦ e + 2`. Since `a` strictly grows (roughly doubling) on
every macro-step and never collapses, the machine runs forever.

Each macro-step decomposes into five phases:
* **`phaseR3`** (`R3` repeated): drains `a` into `b = 2·a`, adding `a` to `e`.
* **`phaseR4`** (`R4` repeated): converts `e` into `c`, emptying `e`.
* A single **`R5`** seeds `d = e_reg = 1`, decrementing `b`.
* **`grindPhase`** (`R2,R1,R1,R1` super-rounds, then an `R2` tail): the interleaved
  grind drains `b` and `c` together into `d`, proved by strong induction on `c`
  (super-rounds cut `c` by 3; a residue tail `c ∈ {0,1,2}` finishes into an `R2`
  transfer chain `r2drain`). This is the intricate core: off the reachable
  diagonal the grind is Collatz-like, but on it the endpoint is affine.
* **`refillK`** (`R3,R2,R2` rounds): refills `a` from `d`, restoring the canonical
  form and bumping `e` by 2.

Author: Claude
Tokens used: 165411
-/

namespace Sz23_694_unofficial_538

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | _ => none

/-- Phase `R3` repeated: with `c = d = 0`, all of `a` moves into `b` (adding `2·a`)
and into `e` (adding `a`). -/
theorem phaseR3 : ∀ a b e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 2 * a, 0, 0, e + a⟩ := by
  intro a; induction a with
  | zero => intro b e; finish
  | succ a ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 2) (e + 1))
    rw [show b + 2 + 2 * a = b + 2 * (a + 1) from by ring,
      show e + 1 + a = e + (a + 1) from by ring]; finish

/-- Phase `R4` repeated: with `a = d = 0`, all of `e` moves into `c`. -/
theorem phaseR4 : ∀ E B cc, (⟨0, B, cc, 0, E⟩ : Q) [fm]⊢* ⟨0, B, cc + E, 0, 0⟩ := by
  intro E; induction E with
  | zero => intro B cc; finish
  | succ E ih =>
    intro B cc
    step fm
    apply stepStar_trans (ih B (cc + 1))
    rw [show cc + 1 + E = cc + (E + 1) from by ring]; finish

/-- `R2` transfer chain: with `c = 0`, `n` units of `b` each add `3` to `a` and
consume one `d`. -/
theorem r2drain : ∀ n a d0 e, (⟨a, n, 0, d0 + n, e⟩ : Q) [fm]⊢* ⟨a + 3 * n, 0, 0, d0, e⟩ := by
  intro n; induction n with
  | zero => intro a d0 e; finish
  | succ n ih =>
    intro a d0 e
    rw [show d0 + (n + 1) = (d0 + n) + 1 from by ring]
    step fm
    apply stepStar_trans (ih (a + 3) d0 e)
    rw [show a + 3 + 3 * n = a + 3 * (n + 1) from by ring]; finish

/-- The grind: with `a = 0`, `e_reg` a spectator, the interleaved `R2,R1,R1,R1`
super-rounds drain `b` and `c` into `d`. The endpoint is affine
(`A = 3·b - 4·c`, `D = d + 2·c - b`), stated equationally to avoid subtraction. -/
theorem grindPhase : ∀ c b d A D e, 1 ≤ d → 3 * b = 4 * c + A → d + 2 * c = b + D →
    (⟨0, b, c, d, e⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, e⟩ := by
  intro c
  induction' c using Nat.strongRecOn with c ih
  rcases c with _ | _ | _ | c'
  · intro b d A D e _hd hA hD
    rw [show d = D + b from by omega, show A = 3 * b from by omega]
    have h := r2drain b 0 D e
    rwa [show 0 + 3 * b = 3 * b from by ring] at h
  · intro b d A D e hd hA hD
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    step fm; step fm
    rw [show d' + 1 = D + b' from by omega, show A = 2 + 3 * b' from by omega]
    exact r2drain b' 2 D e
  · intro b d A D e hd hA hD
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    step fm; step fm; step fm
    rw [show d' + 2 = D + b' from by omega, show A = 1 + 3 * b' from by omega]
    exact r2drain b' 1 D e
  · intro b d A D e hd hA hD
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 4 := ⟨b - 4, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    step fm; step fm; step fm; step fm
    exact ih c' (by omega) b' (d' + 3) A D e (by omega) (by omega) (by omega)

/-- Refill via `R3,R2,R2` rounds: `m` units of `d` (as `2·m`) each add `5` to `a`
and `1` to `e_reg`. -/
theorem refillK : ∀ m A E, (⟨A + 1, 0, 0, 2 * m, E + 1⟩ : Q) [fm]⊢* ⟨A + 1 + 5 * m, 0, 0, 0, E + 1 + m⟩ := by
  intro m; induction m with
  | zero => intro A E; finish
  | succ m ih =>
    intro A E
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A + 5) (E + 1))
    rw [show A + 5 + 1 + 5 * m = A + 1 + 5 * (m + 1) from by ring,
      show E + 1 + 1 + m = E + 1 + (m + 1) from by ring]; finish

/-- Canonical macro-step: `(2e+2+g, 0,0,0, e) ⊢⁺ (5e+6+2g, 0,0,0, e+2)`. -/
theorem macroStep (e g : ℕ) :
    (⟨2 * e + 2 + g, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨5 * e + 6 + 2 * g, 0, 0, 0, e + 2⟩ := by
  have h1 := phaseR3 (2 * e + 2 + g) 0 e
  rw [show 0 + 2 * (2 * e + 2 + g) = 4 * e + 4 + 2 * g from by ring,
    show e + (2 * e + 2 + g) = 3 * e + 2 + g from by ring] at h1
  have h2 := phaseR4 (3 * e + 2 + g) (4 * e + 4 + 2 * g) 0
  rw [show 0 + (3 * e + 2 + g) = 3 * e + 2 + g from by ring] at h2
  have hP := stepStar_trans h1 h2
  have hstep : (⟨0, 4 * e + 4 + 2 * g, 3 * e + 2 + g, 0, 0⟩ : Q) [fm]⊢
      ⟨0, 4 * e + 3 + 2 * g, 3 * e + 2 + g, 1, 1⟩ := by
    rw [show 4 * e + 4 + 2 * g = (4 * e + 3 + 2 * g) + 1 from by ring]; rfl
  have hg := grindPhase (3 * e + 2 + g) (4 * e + 3 + 2 * g) 1 (2 * g + 1) (2 * e + 2) 1
    (by omega) (by ring) (by ring)
  have hk := refillK (e + 1) (2 * g) 0
  rw [show 2 * (e + 1) = 2 * e + 2 from by ring,
    show 2 * g + 1 + 5 * (e + 1) = 5 * e + 6 + 2 * g from by ring,
    show 0 + 1 + (e + 1) = e + 2 from by ring] at hk
  have hgk := stepStar_trans hg hk
  exact stepPlus_stepStar_stepPlus (stepStar_step_stepPlus hP hstep) hgk

/-- Opening: `c₀` reaches the first canonical state `(12, 0, 0, 0, 4)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨12, 0, 0, 0, 4⟩ : Q) := by
  execute fm 34

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨2 * p.1 + 2 + p.2, 0, 0, 0, p.1⟩ : Q)) (4, 2)
  rintro ⟨e, g⟩
  refine ⟨(e + 2, 3 * e + 2 * g), ?_⟩
  show (⟨2 * e + 2 + g, 0, 0, 0, e⟩ : Q) [fm]⊢⁺
    ⟨2 * (e + 2) + 2 + (3 * e + 2 * g), 0, 0, 0, e + 2⟩
  rw [show 2 * (e + 2) + 2 + (3 * e + 2 * g) = 5 * e + 6 + 2 * g from by ring]
  exact macroStep e g

end Sz23_694_unofficial_538
