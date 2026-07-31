import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #290: [35/6, 4/605, 9317/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  1  0
 2  0 -1  0 -2
-1  0  0  1  3
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, D, E)` with `a`, `b`,
`c` empty. Once past the opening the reachable `D` is always even; writing `D = 2·p`
and `E = 2·p + q + 3`, every canonical state advances by the clean affine map
`(p, q) ↦ (2·p + 1, q + 1)`, i.e. `D ↦ 2·D + 2` and `E ↦ 2·D + 2 + (q + 1) + 3`. Since
`p` (hence `D`) doubles on every macro-step and never collapses, the machine runs
forever. Explicitly the canonical states are `D = 3·2ⁿ − 2`, `E = 3·2ⁿ + n`.

Each macro-step decomposes into four phases:
* **Phase A** (`phaseA`, `R4` repeated): drains `d` into `b`.
* A short `R5,R2` opening seeds `(a, c) = (2, 0)` while spending 3 units of `e`.
* **Phase B** (`phaseB`, `R1,R1,R2` rounds): drains the even `b`, converting it into
  `c` and `d` while spending `e`.
* **Drain** (`drain`, an `R2`/`R3` odometer proved by strong induction on `3·c + a`):
  clears `c` and `a`, refuelling `e` via `R3`, and lands on the next canonical state.

Author: Claude Opus 4.8
Tokens used: 125767
-/

namespace Sz23_694_unofficial_290

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+2⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+3⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A (`R4` repeated): with `a = c = 0`, all of `d` moves into `b`. -/
theorem phaseA : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b + D, 0, 0, e⟩ := by
  intro D; induction D with
  | zero => intro b e; rw [show b + 0 = b from by ring]; finish
  | succ D ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) e)
    rw [show b + 1 + D = b + (D + 1) from by ring]; finish

/-- Phase B (`R1,R1,R2` rounds): with `a = 2`, an even `b = 2·m` drains completely,
adding `m` to `c`, `2·m` to `d`, and spending `2·m` of `e`. -/
theorem phaseB : ∀ m c d e, (⟨2, 2 * m, c, d, e + 2 * m⟩ : Q) [fm]⊢* ⟨2, 0, c + m, d + 2 * m, e⟩ := by
  intro m; induction m with
  | zero =>
    intro c d e
    rw [show 2 * 0 = 0 from by ring, show c + 0 = c from by ring, show d + 2 * 0 = d from by ring,
      show e + 2 * 0 = e from by ring]
    finish
  | succ m ih =>
    intro c d e
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (c + 1) (d + 2) e)
    rw [show c + (m + 1) = c + 1 + m from by ring,
      show d + (2 * m + 1 + 1) = d + 2 + 2 * m from by ring]
    finish

/-- Pure `R3` drain: with `b = c = 0`, all of `a` drains, adding `a` to `d` and `3·a`
to `e`. -/
theorem drainA : ∀ a d e, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + a, e + 3 * a⟩ := by
  intro a; induction a with
  | zero => intro d e; rw [show d + 0 = d from by ring, show e + 3 * 0 = e from by ring]; finish
  | succ a ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 1) (e + 3))
    rw [show d + (a + 1) = d + 1 + a from by ring, show e + 3 * (a + 1) = e + 3 + 3 * a from by ring]
    finish

/-- The odometer drain (`R2`/`R3` interleave), proved by strong induction on the
measure `3·c + a`: from `(a+1, 0, c, d, e)` the machine clears `c` and `a`, landing on
`(0, 0, 0, d + (a+1) + 2·c, e + 3·(a+1) + 4·c)`. `R2` fires while `e ≥ 2` (spending
`c`); otherwise `R3` refuels `e`. -/
theorem drain : ∀ s a c d e, 3 * c + (a + 1) = s →
    (⟨a + 1, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + (a + 1) + 2 * c, e + 3 * (a + 1) + 4 * c⟩ := by
  intro s
  induction' s using Nat.strongRecOn with s ih
  intro a c d e hs
  rcases c with _ | c
  · rw [show d + (a + 1) + 2 * 0 = d + (a + 1) from by ring,
      show e + 3 * (a + 1) + 4 * 0 = e + 3 * (a + 1) from by ring]
    exact drainA (a + 1) d e
  · rcases e with _ | _ | e
    · -- e = 0: fire R3 then R2, then recurse (measure drops by 2)
      step fm; step fm
      apply stepStar_trans (ih (3 * c + a + 2) (by omega) (a + 1) c (d + 1) 1 (by omega))
      rw [show d + (a + 1) + 2 * (c + 1) = d + 1 + (a + 1 + 1) + 2 * c from by ring,
        show 0 + 3 * (a + 1) + 4 * (c + 1) = 1 + 3 * (a + 1 + 1) + 4 * c from by ring]
      finish
    · -- e = 1: fire R3 then R2, then recurse (measure drops by 2)
      step fm; step fm
      apply stepStar_trans (ih (3 * c + a + 2) (by omega) (a + 1) c (d + 1) 2 (by omega))
      rw [show d + (a + 1) + 2 * (c + 1) = d + 1 + (a + 1 + 1) + 2 * c from by ring,
        show 1 + 3 * (a + 1) + 4 * (c + 1) = 2 + 3 * (a + 1 + 1) + 4 * c from by ring]
      finish
    · -- e ≥ 2: fire R2, then recurse (measure drops by 1)
      step fm
      apply stepStar_trans (ih (3 * c + a + 3) (by omega) (a + 2) c d e (by omega))
      rw [show d + (a + 1) + 2 * (c + 1) = d + (a + 2 + 1) + 2 * c from by ring,
        show e + 2 + 3 * (a + 1) + 4 * (c + 1) = e + 3 * (a + 2 + 1) + 4 * c from by ring]
      finish

/-- Canonical macro-step: `(0,0,0,2p,2p+q+3) ⊢⁺ (0,0,0,4p+2,4p+q+6)`. -/
theorem macroStep (p q : ℕ) :
    (⟨0, 0, 0, 2 * p, 2 * p + q + 3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4 * p + 2, 4 * p + q + 6⟩ := by
  have pA : (⟨0, 0, 0, 2 * p, 2 * p + q + 3⟩ : Q) [fm]⊢* ⟨0, 2 * p, 0, 0, 2 * p + q + 3⟩ := by
    have h := phaseA (2 * p) 0 (2 * p + q + 3)
    rwa [show (0 : ℕ) + 2 * p = 2 * p from by ring] at h
  have p1 : (⟨0, 2 * p, 0, 0, 2 * p + q + 3⟩ : Q) [fm]⊢⁺ ⟨2, 2 * p, 0, 0, 2 * p + q⟩ := by
    step fm; step fm; finish
  have pB : (⟨2, 2 * p, 0, 0, 2 * p + q⟩ : Q) [fm]⊢* ⟨2, 0, p, 2 * p, q⟩ := by
    have h := phaseB p 0 0 q
    rwa [show q + 2 * p = 2 * p + q from by ring, show (0 : ℕ) + p = p from by ring,
      show (0 : ℕ) + 2 * p = 2 * p from by ring] at h
  have pD : (⟨2, 0, p, 2 * p, q⟩ : Q) [fm]⊢* ⟨0, 0, 0, 4 * p + 2, 4 * p + q + 6⟩ := by
    have h := drain (3 * p + 2) 1 p (2 * p) q (by ring)
    rwa [show 2 * p + (1 + 1) + 2 * p = 4 * p + 2 from by ring,
      show q + 3 * (1 + 1) + 4 * p = 4 * p + q + 6 from by ring] at h
  apply stepStar_stepPlus_stepPlus pA
  apply stepPlus_stepStar_stepPlus p1
  exact stepStar_trans pB pD

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 4, 7⟩ : Q)) (by execute fm 9)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun pq => (⟨0, 0, 0, 2 * pq.1, 2 * pq.1 + pq.2 + 3⟩ : Q)) (2, 0)
  rintro ⟨p, q⟩
  refine ⟨(2 * p + 1, q + 1), ?_⟩
  show (⟨0, 0, 0, 2 * p, 2 * p + q + 3⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 2 * (2 * p + 1), 2 * (2 * p + 1) + (q + 1) + 3⟩
  rw [show 2 * (2 * p + 1) = 4 * p + 2 from by ring,
    show 4 * p + 2 + (q + 1) + 3 = 4 * p + q + 6 from by ring]
  exact macroStep p q

end Sz23_694_unofficial_290
