import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #348: [4/15, 99/14, 3575/2, 7/11, 3/13]

Vector representation:
```
 2 -1 -1  0  0  0
-1  2  0 -1  1  0
-1  0  2  0  1  1
 0  0  0  1 -1  0
 0  1  0  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e,f)`, the orbit settles onto the canonical family
`(0,0,C,0,E,F)` (registers `c`, `e`, `f` nonzero).  From such a state a fully
understood cascade runs and returns to the next canonical state:

* `R4` drains `e` into `d`: `(0,0,C,0,E,F) ⊢* (0,0,C,E,0,F)`.
* An `R5,R1` opener starts an `R2,R1,R1` super-round that consumes `c` in pairs
  and `d` one at a time while growing `a`; a short residue tail (depending on the
  parity of `C`) empties the remaining `d` into `b`, landing on `(2C-E, 2E-C+1, 0, 0, E, F-1)`.
* An `R3,R1,R1` super-round then drains `b` in pairs, and a final `R3` phase drains
  `a` back into `c`, `e`, `f`.

Both parities of `C` produce the *same* affine next state, so the induced map on
`(C,E,F)` is `C ↦ C+4E+3`, `E ↦ 4E+2`, `F ↦ F+3E+1`.  The invariants `C ≤ 2E`
and `E+1 ≤ 2C` are self-maintaining and always satisfied by the reachable orbit,
so every canonical state reaches a next canonical state in a positive number of
steps and the machine never halts.

Author: Claude
Tokens used: 164010
-/

namespace Sz23_694_unofficial_348

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+2, b, c, d, e, f⟩
  | ⟨a+1, b, c, d+1, e, f⟩ => some ⟨a, b+2, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+2, d, e+1, f+1⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-- `R4` drain: with `a = b = 0`, all of `e` moves into `d`. -/
theorem phaseR4 : ∀ k c d f, (⟨0, 0, c, d, k, f⟩ : Q) [fm]⊢* ⟨0, 0, c, d + k, 0, f⟩ := by
  intro k
  induction k with
  | zero =>
    intro c d f
    rw [show d + 0 = d from by ring]
    finish
  | succ k ih =>
    intro c d f
    step fm
    apply stepStar_trans (ih c (d + 1) f)
    rw [show (d + 1) + k = d + (k + 1) from by ring]
    finish

/-- `R2` drain: with `c = 0`, all of `d` moves into `b` (doubled), pushing `e` up. -/
theorem phaseR2drain : ∀ k a b e f, (⟨a + k, b, 0, k, e, f⟩ : Q) [fm]⊢* ⟨a, b + 2 * k, 0, 0, e + k, f⟩ := by
  intro k
  induction k with
  | zero =>
    intro a b e f
    rw [show a + 0 = a from by ring, show b + 2 * 0 = b from by ring, show e + 0 = e from by ring]
    finish
  | succ k ih =>
    intro a b e f
    rw [show a + (k + 1) = (a + k) + 1 from by ring, show (k + 1) = k + 1 from by ring]
    step fm
    apply stepStar_trans (ih a (b + 2) (e + 1) f)
    rw [show (b + 2) + 2 * k = b + 2 * (k + 1) from by ring,
      show (e + 1) + k = e + (k + 1) from by ring]
    finish

/-- `R2,R1,R1` super-round, `k` times: consume `c` in pairs and `d` one at a time. -/
theorem loopB : ∀ k a c d e f,
    (⟨a + 1, 0, c + 2 * k, d + k, e, f⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * k, 0, c, d, e + k, f⟩ := by
  intro k
  induction k with
  | zero =>
    intro a c d e f
    rw [show c + 2 * 0 = c from by ring, show d + 0 = d from by ring,
      show a + 1 + 3 * 0 = a + 1 from by ring, show e + 0 = e from by ring]
    finish
  | succ k ih =>
    intro a c d e f
    rw [show c + 2 * (k + 1) = c + 2 * k + 1 + 1 from by ring,
      show d + (k + 1) = (d + k) + 1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a + 3) c d (e + 1) f)
    rw [show (a + 3) + 1 + 3 * k = a + 1 + 3 * (k + 1) from by ring,
      show (e + 1) + k = e + (k + 1) from by ring]
    finish

/-- `R3,R1,R1` super-round, `k` times: consume `b` in pairs while growing `a`, `e`, `f`. -/
theorem loopD : ∀ k a b e f,
    (⟨a + 1, b + 2 * k, 0, 0, e, f⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * k, b, 0, 0, e + k, f + k⟩ := by
  intro k
  induction k with
  | zero =>
    intro a b e f
    rw [show b + 2 * 0 = b from by ring, show a + 1 + 3 * 0 = a + 1 from by ring,
      show e + 0 = e from by ring, show f + 0 = f from by ring]
    finish
  | succ k ih =>
    intro a b e f
    rw [show b + 2 * (k + 1) = b + 2 * k + 1 + 1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a + 3) b (e + 1) (f + 1))
    rw [show (a + 3) + 1 + 3 * k = a + 1 + 3 * (k + 1) from by ring,
      show (e + 1) + k = e + (k + 1) from by ring,
      show (f + 1) + k = f + (k + 1) from by ring]
    finish

/-- `R3` drain: with `b = d = 0`, all of `a` moves into `c` (doubled), `e`, `f`. -/
theorem phaseR3drain : ∀ k c e f, (⟨k, 0, c, 0, e, f⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * k, 0, e + k, f + k⟩ := by
  intro k
  induction k with
  | zero =>
    intro c e f
    rw [show c + 2 * 0 = c from by ring, show e + 0 = e from by ring, show f + 0 = f from by ring]
    finish
  | succ k ih =>
    intro c e f
    step fm
    apply stepStar_trans (ih (c + 2) (e + 1) (f + 1))
    rw [show (c + 2) + 2 * k = c + 2 * (k + 1) from by ring,
      show (e + 1) + k = e + (k + 1) from by ring,
      show (f + 1) + k = f + (k + 1) from by ring]
    finish

/-- The canonical macro for even `C = 2s+2`. -/
theorem cycleEven (s v Fp : ℕ) (hv : v ≤ 3 * s + 2) :
    (⟨0, 0, 2 * s + 2, 0, s + 1 + v, Fp + 1⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 6 * s + 9 + 4 * v, 0, 4 * s + 6 + 4 * v, Fp + 3 * s + 5 + 3 * v⟩ := by
  obtain ⟨p, hp⟩ : ∃ p, 3 * s + 3 = p + v := ⟨3 * s + 3 - v, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  -- Phase A: R4 drain e -> d
  apply stepStar_stepPlus_stepPlus (phaseR4 (s + 1 + v) (2 * s + 2) 0 (Fp + 1))
  rw [Nat.zero_add]
  -- Opener: R5 then R1
  step fm
  step fm
  -- loopB (k = s)
  rw [show (2 * s + 1 : ℕ) = 1 + 2 * s from by ring,
    show (s + 1 + v : ℕ) = (v + 1) + s from by ring]
  apply stepStar_trans (loopB s 1 1 (v + 1) 0 Fp)
  rw [show (1 + 1 + 3 * s : ℕ) = 3 * s + 1 + 1 from by ring, show (0 + s : ℕ) = s from by ring]
  -- residue tail (r = 1): R2, R1, then R2-drain the remaining d
  step fm
  step fm
  rw [show (3 * s + 1 + 2 : ℕ) = p + v from by omega]
  apply stepStar_trans (phaseR2drain v p 1 (s + 1) Fp)
  -- loopD (k = v): drain b in pairs, leaving b = 1
  rw [hq]
  apply stepStar_trans (loopD v q 1 ((s + 1) + v) Fp)
  -- D-finish: R3, R1 to reach R3-drain start
  rw [show (q + 1 + 3 * v : ℕ) = q + 3 * v + 1 from by ring]
  step fm
  step fm
  -- Phase E: R3 drain a -> c
  apply stepStar_trans (phaseR3drain (q + 3 * v + 2) 1 ((s + 1) + v + v + 1) (Fp + v + 1))
  rw [show (1 + 2 * (q + 3 * v + 2) : ℕ) = 6 * s + 9 + 4 * v from by omega,
    show ((s + 1) + v + v + 1) + (q + 3 * v + 2) = 4 * s + 6 + 4 * v from by omega,
    show (Fp + v + 1) + (q + 3 * v + 2) = Fp + 3 * s + 5 + 3 * v from by omega]
  finish

/-- The canonical macro for odd `C = 2s+1`. -/
theorem cycleOdd (s v Fp : ℕ) (hv : v ≤ 3 * s) :
    (⟨0, 0, 2 * s + 1, 0, s + 1 + v, Fp + 1⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 6 * s + 8 + 4 * v, 0, 4 * s + 6 + 4 * v, Fp + 3 * s + 5 + 3 * v⟩ := by
  obtain ⟨p, hp⟩ : ∃ p, 3 * s + 2 = p + (v + 1) := ⟨3 * s + 2 - (v + 1), by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  -- Phase A: R4 drain e -> d
  apply stepStar_stepPlus_stepPlus (phaseR4 (s + 1 + v) (2 * s + 1) 0 (Fp + 1))
  rw [Nat.zero_add]
  -- Opener: R5 then R1
  step fm
  step fm
  -- loopB (k = s)
  rw [show (2 * s : ℕ) = 0 + 2 * s from by ring,
    show (s + 1 + v : ℕ) = (v + 1) + s from by ring]
  apply stepStar_trans (loopB s 1 0 (v + 1) 0 Fp)
  rw [show (1 + 1 + 3 * s : ℕ) = p + (v + 1) from by omega, show (0 + s : ℕ) = s from by ring]
  -- residue tail (r = 0): R2-drain the remaining d (all v+1 of it)
  apply stepStar_trans (phaseR2drain (v + 1) p 0 s Fp)
  -- loopD (k = v+1): drain b in pairs, leaving b = 0
  rw [hq]
  apply stepStar_trans (loopD (v + 1) q 0 (s + (v + 1)) Fp)
  -- Phase E: R3 drain a -> c (b already 0)
  apply stepStar_trans (phaseR3drain (q + 1 + 3 * (v + 1)) 0 (s + (v + 1) + (v + 1)) (Fp + (v + 1)))
  rw [show (0 + 2 * (q + 1 + 3 * (v + 1)) : ℕ) = 6 * s + 8 + 4 * v from by omega,
    show (s + (v + 1) + (v + 1)) + (q + 1 + 3 * (v + 1)) = 4 * s + 6 + 4 * v from by omega,
    show (Fp + (v + 1)) + (q + 1 + 3 * (v + 1)) = Fp + 3 * s + 5 + 3 * v from by omega]
  finish

/-- The canonical macro: one full cycle of the canonical family. -/
theorem cycle (C E F : ℕ) (h1 : 1 ≤ E) (h2 : 1 ≤ F) (hCE : C ≤ 2 * E) (hEC : E + 1 ≤ 2 * C) :
    (⟨0, 0, C, 0, E, F⟩ : Q) [fm]⊢⁺ ⟨0, 0, C + 4 * E + 3, 0, 4 * E + 2, F + 3 * E + 1⟩ := by
  obtain ⟨Fp, rfl⟩ : ∃ Fp, F = Fp + 1 := ⟨F - 1, by omega⟩
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' C
  · -- even
    obtain ⟨s, rfl⟩ : ∃ s, C = 2 * s + 2 := ⟨t - 1, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, E = s + 1 + v := ⟨E - (s + 1), by omega⟩
    have hv : v ≤ 3 * s + 2 := by omega
    rw [show (2 * s + 2) + 4 * (s + 1 + v) + 3 = 6 * s + 9 + 4 * v from by ring,
      show 4 * (s + 1 + v) + 2 = 4 * s + 6 + 4 * v from by ring,
      show (Fp + 1) + 3 * (s + 1 + v) + 1 = Fp + 3 * s + 5 + 3 * v from by ring]
    exact cycleEven s v Fp hv
  · -- odd
    obtain ⟨s, rfl⟩ : ∃ s, C = 2 * s + 1 := ⟨t, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, E = s + 1 + v := ⟨E - (s + 1), by omega⟩
    have hv : v ≤ 3 * s := by omega
    rw [show (2 * s + 1) + 4 * (s + 1 + v) + 3 = 6 * s + 8 + 4 * v from by ring,
      show 4 * (s + 1 + v) + 2 = 4 * s + 6 + 4 * v from by ring,
      show (Fp + 1) + 3 * (s + 1 + v) + 1 = Fp + 3 * s + 5 + 3 * v from by ring]
    exact cycleOdd s v Fp hv

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 2, 0, 1, 1⟩ : Q)) (by execute fm 1)
  refine progress_nonhalt
    (fun q => ∃ C E F, q = (⟨0, 0, C, 0, E, F⟩ : Q) ∧ 1 ≤ E ∧ 1 ≤ F ∧ C ≤ 2 * E ∧ E + 1 ≤ 2 * C)
    ?_ ?_
  · rintro q ⟨C, E, F, rfl, h1, h2, hCE, hEC⟩
    refine ⟨⟨0, 0, C + 4 * E + 3, 0, 4 * E + 2, F + 3 * E + 1⟩,
      ⟨C + 4 * E + 3, 4 * E + 2, F + 3 * E + 1, rfl, by omega, by omega, by omega, by omega⟩, ?_⟩
    exact cycle C E F h1 h2 hCE hEC
  · exact ⟨2, 1, 1, rfl, by omega, by omega, by omega, by omega⟩

end Sz23_694_unofficial_348
