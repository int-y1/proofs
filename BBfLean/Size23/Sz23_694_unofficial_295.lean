import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #295: [35/6, 6655/2, 4/847, 3/5, 7/11]

Vector representation:
```
-1 -1  1  1  0
-1  0  1  0  3
 2  0  0 -1 -2
 0  1 -1  0  0
 0  0  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, C, 0, E)` with `a`, `b`,
`d` empty. Once past the opening the reachable `C` is always even; writing `C = 2·p`
and `E = 2·p + q + 3`, every canonical state advances by the clean affine map
`(p, q) ↦ (2·p + 1, q + 1)`, i.e. `C ↦ 2·C + 2`. Since `p` (hence `C`) doubles on every
macro-step and never collapses, the machine runs forever. Explicitly the canonical
states are `C = 3·2ⁿ − 2`, `E = 3·2ⁿ + n`.

This machine is register `c ↔ d`-relabeled from holdout #290, but its rule priorities
differ in the drain phase: here `a` drains fully (via the `a↦c` rule) before the `d↦a`
refuel rule fires, whereas #290 refuels eagerly. Each macro-step decomposes into:
* **Phase A** (`phaseA`, `R4` repeated): drains `c` into `b`.
* A short `R5,R3` opening seeds `a = 2` while spending 3 units of `e`.
* **Phase B** (`phaseB`, `R1,R1,R3` rounds): drains the even `b`, converting it into
  `c` and `d` while spending `e`.
* **Drain** (`drain`, an `R2`/`R3` odometer by induction on `d`): repeatedly drains `a`
  into `c` (refuelling `e` via `R2`), then converts one `d` into two `a` via `R3`,
  landing on the next canonical state.

Author: Claude Opus 4.8
Tokens used: 81911
-/

namespace Sz23_694_unofficial_295

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+3⟩
  | ⟨a, b, c, d+1, e+2⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Phase A (`R4` repeated): with `a = d = 0`, all of `c` moves into `b`. -/
theorem phaseA : ∀ C b e, (⟨0, b, C, 0, e⟩ : Q) [fm]⊢* ⟨0, b + C, 0, 0, e⟩ := by
  intro C; induction C with
  | zero => intro b e; rw [show b + 0 = b from by ring]; finish
  | succ C ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) e)
    rw [show b + 1 + C = b + (C + 1) from by ring]; finish

/-- Phase B (`R1,R1,R3` rounds): with `a = 2`, an even `b = 2·m` drains completely,
adding `2·m` to `c`, `m` to `d`, and spending `2·m` of `e`. -/
theorem phaseB : ∀ m c d e, (⟨2, 2 * m, c, d, e + 2 * m⟩ : Q) [fm]⊢* ⟨2, 0, c + 2 * m, d + m, e⟩ := by
  intro m; induction m with
  | zero =>
    intro c d e
    rw [show 2 * 0 = 0 from by ring, show c + 2 * 0 = c from by ring, show d + 0 = d from by ring,
      show e + 2 * 0 = e from by ring]
    finish
  | succ m ih =>
    intro c d e
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (c + 2) (d + 1) e)
    rw [show c + (2 * m + 1 + 1) = c + 2 + 2 * m from by ring,
      show d + (m + 1) = d + 1 + m from by ring]
    finish

/-- Pure `R2` drain: with `a` draining, all of `a` moves into `c`, adding `a` to `c` and
`3·a` to `e`; `d` is a spectator (`R2` outranks `R3`). -/
theorem drainA : ∀ a c d e, (⟨a, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + a, d, e + 3 * a⟩ := by
  intro a; induction a with
  | zero => intro c d e; rw [show c + 0 = c from by ring, show e + 3 * 0 = e from by ring]; finish
  | succ a ih =>
    intro c d e
    step fm
    apply stepStar_trans (ih (c + 1) d (e + 3))
    rw [show c + (a + 1) = c + 1 + a from by ring, show e + 3 * (a + 1) = e + 3 + 3 * a from by ring]
    finish

/-- The odometer drain (`R2`/`R3` interleave), by induction on `d`: from `(a, 0, c, d, e)`
with `e + 3·a ≥ 2`, the machine clears `a` and `d`, landing on
`(0, 0, c + a + 2·d, 0, e + 3·a + 4·d)`. Each `d`-unit costs one `R3` (converting `d` to
two `a`, spending `e`) followed by draining those `a` back into `c` via `R2`. -/
theorem drain : ∀ d a c e, e + 3 * a ≥ 2 →
    (⟨a, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + a + 2 * d, 0, e + 3 * a + 4 * d⟩ := by
  intro d; induction d with
  | zero =>
    intro a c e _
    rw [show c + a + 2 * 0 = c + a from by ring, show e + 3 * a + 4 * 0 = e + 3 * a from by ring]
    exact drainA a c 0 e
  | succ d ih =>
    intro a c e h
    apply stepStar_trans (drainA a c (d + 1) e)
    obtain ⟨f, hf⟩ : ∃ f, e + 3 * a = f + 2 := ⟨e + 3 * a - 2, by omega⟩
    rw [hf]
    step fm
    apply stepStar_trans (ih 2 (c + a) f (by omega))
    rw [show c + a + 2 * (d + 1) = c + a + 2 + 2 * d from by ring,
      show f + 2 + 4 * (d + 1) = f + 3 * 2 + 4 * d from by ring]
    finish

/-- Canonical macro-step: `(0,0,2p,0,2p+q+3) ⊢⁺ (0,0,4p+2,0,4p+q+6)`. -/
theorem macroStep (p q : ℕ) :
    (⟨0, 0, 2 * p, 0, 2 * p + q + 3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4 * p + 2, 0, 4 * p + q + 6⟩ := by
  have pA : (⟨0, 0, 2 * p, 0, 2 * p + q + 3⟩ : Q) [fm]⊢* ⟨0, 2 * p, 0, 0, 2 * p + q + 3⟩ := by
    have h := phaseA (2 * p) 0 (2 * p + q + 3)
    rwa [show (0 : ℕ) + 2 * p = 2 * p from by ring] at h
  have p1 : (⟨0, 2 * p, 0, 0, 2 * p + q + 3⟩ : Q) [fm]⊢⁺ ⟨2, 2 * p, 0, 0, 2 * p + q⟩ := by
    step fm; step fm; finish
  have pB : (⟨2, 2 * p, 0, 0, 2 * p + q⟩ : Q) [fm]⊢* ⟨2, 0, 2 * p, p, q⟩ := by
    have h := phaseB p 0 0 q
    rwa [show q + 2 * p = 2 * p + q from by ring, show (0 : ℕ) + 2 * p = 2 * p from by ring,
      show (0 : ℕ) + p = p from by ring] at h
  have pD : (⟨2, 0, 2 * p, p, q⟩ : Q) [fm]⊢* ⟨0, 0, 4 * p + 2, 0, 4 * p + q + 6⟩ := by
    have h := drain p 2 (2 * p) q (by omega)
    rwa [show 2 * p + 2 + 2 * p = 4 * p + 2 from by ring,
      show q + 3 * 2 + 4 * p = 4 * p + q + 6 from by ring] at h
  apply stepStar_stepPlus_stepPlus pA
  apply stepPlus_stepStar_stepPlus p1
  exact stepStar_trans pB pD

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 4, 0, 7⟩ : Q)) (by execute fm 9)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun pq => (⟨0, 0, 2 * pq.1, 0, 2 * pq.1 + pq.2 + 3⟩ : Q)) (2, 0)
  rintro ⟨p, q⟩
  refine ⟨(2 * p + 1, q + 1), ?_⟩
  show (⟨0, 0, 2 * p, 0, 2 * p + q + 3⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 2 * (2 * p + 1), 0, 2 * (2 * p + 1) + (q + 1) + 3⟩
  rw [show 2 * (2 * p + 1) = 4 * p + 2 from by ring,
    show 4 * p + 2 + (q + 1) + 3 = 4 * p + q + 6 from by ring]
  exact macroStep p q

end Sz23_694_unofficial_295
