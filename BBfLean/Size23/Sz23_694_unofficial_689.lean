import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #689: [99/35, 44/5, 25/6, 49/11, 5/2]

Vector representation:
```
 0  2 -1 -1  1
 2  0 -1  0  1
-1 -1  2  0  0
 0  0  0  2 -1
-1  0  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine shares the macro table of the proven #611 cluster (same canonical family
and same affine size map), but the fraction order flips rule priority, so the internal
phase lemmas are re-derived directly. The reachable orbit runs through the canonical
family `(C, 0, 0, 0, E)` (registers `b`, `c`, `d` empty) with `C = E + 1 + p` and
`E ≥ 1`. On the pair `(C, E)` the machine advances by the clean affine map
`E ↦ 8·E + 1`, `C ↦ C + 8·E + 1`, so both registers grow without bound and the machine
runs forever. Each macro-step decomposes uniformly (no parity split): an `R4` chain
moving `e` into `d` (`d = 2E`), an `R5` opener, a first `R1`, a block of `R3,R1,R1`
super-rounds draining `d` two units at a time, a short `R3,R1,R2` tail, and finally a
block of `R3,R2,R2` super-rounds draining `b` and refilling the size register. The
canonical states are parameterized additively by `(f, p) ∈ ℕ²` as
`(f+2+p, 0, 0, 0, f+1)`, mapping to `(f, p) ↦ (8f+8, f+1+p)`, covering every reachable
canonical state.

Author: Claude
Tokens used: 108763
-/

namespace Sz23_694_unofficial_689

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-! ## Single-step lemmas (each fires the indicated match arm). -/

theorem r1 : ∀ a b c d e, ((a, b, c+1, d+1, e) : Q) [fm]⊢ (a, b+2, c, d, e+1) :=
  fun _ _ _ _ _ => rfl
theorem r2 : ∀ a b c e, ((a, b, c+1, 0, e) : Q) [fm]⊢ (a+2, b, c, 0, e+1) :=
  fun _ _ _ _ => rfl
theorem r3 : ∀ a b d e, ((a+1, b+1, 0, d, e) : Q) [fm]⊢ (a, b, 2, d, e) :=
  fun _ _ _ _ => rfl
theorem r4 : ∀ a d e, ((a, 0, 0, d, e+1) : Q) [fm]⊢ (a, 0, 0, d+2, e) := by
  intro a d e; rcases a with _ | a <;> rfl
theorem r5 : ∀ a d, ((a+1, 0, 0, d, 0) : Q) [fm]⊢ (a, 0, 1, d, 0) :=
  fun _ _ => rfl

/-! ## Phase lemmas. -/

/-- `R4` chain: with `a` fixed and `b = c = 0`, every unit of `e` moves two into `d`. -/
theorem phaseA : ∀ e a d, ((a, 0, 0, d, e) : Q) [fm]⊢* (a, 0, 0, d + 2 * e, 0) := by
  intro e
  induction e with
  | zero => intro a d; rw [show d + 2 * 0 = d from by ring]; finish
  | succ e ih =>
    intro a d
    apply stepStar_trans (step_stepStar (r4 a d e))
    apply stepStar_trans (ih a (d + 2))
    rw [show (d + 2) + 2 * e = d + 2 * (e + 1) from by ring]; finish

/-- `R3,R1,R1` super-round: with `c = 0` and `b ≥ 1`, each round spends one unit of `a`
and two of `d`, growing `b` by three and `e` by two. -/
theorem phaseB : ∀ k a b d e,
    ((a + k, b + 1, 0, d + 2 * k, e) : Q) [fm]⊢* (a, b + 1 + 3 * k, 0, d, e + 2 * k) := by
  intro k
  induction k with
  | zero =>
    intro a b d e
    rw [show a + 0 = a from by ring, show d + 2 * 0 = d from by ring,
      show b + 1 + 3 * 0 = b + 1 from by ring, show e + 2 * 0 = e from by ring]; finish
  | succ k ih =>
    intro a b d e
    rw [show a + (k + 1) = (a + k) + 1 from by ring,
      show d + 2 * (k + 1) = ((d + 2 * k) + 1) + 1 from by ring]
    apply stepStar_trans (step_stepStar (r3 (a + k) b (((d + 2 * k) + 1) + 1) e))
    apply stepStar_trans (step_stepStar (r1 (a + k) b 1 ((d + 2 * k) + 1) e))
    apply stepStar_trans (step_stepStar (r1 (a + k) (b + 2) 0 (d + 2 * k) (e + 1)))
    apply stepStar_trans (ih a (b + 3) d (e + 2))
    rw [show (b + 3) + 1 + 3 * k = b + 1 + 3 * (k + 1) from by ring,
      show (e + 2) + 2 * k = e + 2 * (k + 1) from by ring]; finish

/-- `R3,R2,R2` super-round: with `c = d = 0` and `a ≥ 1`, each round spends one unit of
`b`, growing `a` by three and `e` by two; drains `b` fully. -/
theorem phaseC : ∀ k a e, ((a + 1, k, 0, 0, e) : Q) [fm]⊢* (a + 1 + 3 * k, 0, 0, 0, e + 2 * k) := by
  intro k
  induction k with
  | zero =>
    intro a e
    rw [show a + 1 + 3 * 0 = a + 1 from by ring, show e + 2 * 0 = e from by ring]; finish
  | succ k ih =>
    intro a e
    apply stepStar_trans (step_stepStar (r3 a k 0 e))
    apply stepStar_trans (step_stepStar (r2 a k 1 e))
    apply stepStar_trans (step_stepStar (r2 (a + 2) k 0 (e + 1)))
    apply stepStar_trans (ih (a + 3) (e + 2))
    rw [show (a + 3) + 1 + 3 * k = a + 1 + 3 * (k + 1) from by ring,
      show (e + 2) + 2 * k = e + 2 * (k + 1) from by ring]; finish

/-! ## Canonical macro. -/

/-- Canonical advance: `(f+2+p, 0, 0, 0, f+1) ⊢* (9f+11+p, 0, 0, 0, 8f+9)`. -/
theorem macroStar (f p : ℕ) :
    ((f + 2 + p, 0, 0, 0, f + 1) : Q) [fm]⊢* (9 * f + 11 + p, 0, 0, 0, 8 * f + 9) := by
  apply stepStar_trans (phaseA (f + 1) (f + 2 + p) 0)
  rw [show (0 : ℕ) + 2 * (f + 1) = 2 * f + 2 from by ring,
    show f + 2 + p = (f + 1 + p) + 1 from by ring]
  apply stepStar_trans (step_stepStar (r5 (f + 1 + p) (2 * f + 2)))
  rw [show (2 * f + 2 : ℕ) = (2 * f + 1) + 1 from by ring]
  apply stepStar_trans (step_stepStar (r1 (f + 1 + p) 0 0 (2 * f + 1) 0))
  rw [show f + 1 + p = (1 + p) + f from by ring, show (2 * f + 1 : ℕ) = 1 + 2 * f from by ring]
  apply stepStar_trans (phaseB f (1 + p) 1 1 1)
  rw [show (1 : ℕ) + 1 + 3 * f = 3 * f + 2 from by ring,
    show (1 : ℕ) + 2 * f = 2 * f + 1 from by ring, show (1 : ℕ) + p = p + 1 from by ring]
  apply stepStar_trans (step_stepStar (r3 p (3 * f + 1) 1 (2 * f + 1)))
  apply stepStar_trans (step_stepStar (r1 p (3 * f + 1) 1 0 (2 * f + 1)))
  apply stepStar_trans (step_stepStar (r2 p (3 * f + 3) 0 (2 * f + 2)))
  apply stepStar_trans (phaseC (3 * f + 3) (p + 1) (2 * f + 3))
  rw [show (p + 1) + 1 + 3 * (3 * f + 3) = 9 * f + 11 + p from by ring,
    show (2 * f + 3) + 2 * (3 * f + 3) = 8 * f + 9 from by ring]; finish

theorem main_trans (f p : ℕ) :
    ((f + 2 + p, 0, 0, 0, f + 1) : Q) [fm]⊢⁺ (9 * f + 11 + p, 0, 0, 0, 8 * f + 9) :=
  stepStar_stepPlus (macroStar f p) (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((2, 0, 0, 0, 1) : Q)) (by execute fm 2)
  apply progress_nonhalt (fun q => ∃ f p, q = ((f + 2 + p, 0, 0, 0, f + 1) : Q))
  · rintro q ⟨f, p, rfl⟩
    refine ⟨(9 * f + 11 + p, 0, 0, 0, 8 * f + 9), ⟨8 * f + 8, f + 1 + p, ?_⟩, main_trans f p⟩
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) <;> ring
  · exact ⟨0, 0, rfl⟩

end Sz23_694_unofficial_689
