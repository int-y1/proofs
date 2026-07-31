import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #457: [63/10, 847/2, 4/33, 25/7, 2/11]

Vector representation:
```
-1  2 -1  1  0
-1  0  0  1  2
 2 -1  0  0 -1
 0  0  2 -1  0
 1  0  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit settles into the canonical family `(0, 0, 2C, 0, e)` (registers
`a`, `b`, `d` empty, `c` always even). On the pair `(c, e)` the machine advances by a
clean affine map `c ↦ 8·c + 2`, `e ↦ 4·c + e + 1`, so both registers grow without
bound and the machine runs forever. Writing `c = 2C = 2(m+1)` and `e = m + s + 2`
(so the reachable states are exactly `(m, s) ∈ ℕ²`), one macro-step sends
`(m, s) ↦ (8m+8, m+s+1)`. Each macro decomposes into: an `R5,R1` opener, an
`R1,R1,R3` super-round consuming `c` while filling `b` and `d`, a short `R1,R2`
crossover once `c` is spent, an `R3,R2,R2` super-round draining `b` back into `d`
and `e`, and a final `R4` chain refilling `c = 2d` for the next canonical state.
The family is a single deterministic odometer, so `progress_nonhalt_simple` applies.

Author: Claude
Tokens used: 78459
-/

namespace Sz23_694_unofficial_457

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas (each fires the indicated match arm). -/

theorem r1 : ∀ a b c d e, ((a+1, b, c+1, d, e) : Q) [fm]⊢ (a, b+2, c, d+1, e) :=
  fun _ _ _ _ _ => rfl
theorem r2 : ∀ a b d e, ((a+1, b, 0, d, e) : Q) [fm]⊢ (a, b, 0, d+1, e+2) := by
  intro a b d e; rcases b with _ | b <;> rfl
theorem r3 : ∀ b c d e, ((0, b+1, c, d, e+1) : Q) [fm]⊢ (2, b, c, d, e) := by
  intro b c d e; rcases c with _ | c <;> rcases d with _ | d <;> rfl
theorem r4 : ∀ c d e, ((0, 0, c, d+1, e) : Q) [fm]⊢ (0, 0, c+2, d, e) := by
  intro c d e; rcases c with _ | c <;> rcases d with _ | d <;> rfl
theorem r5 : ∀ c e, ((0, 0, c, 0, e+1) : Q) [fm]⊢ (1, 0, c, 0, e) := by
  intro c e; rcases c with _ | c <;> rfl

/-! ## Phase lemmas. -/

/-- `R1,R1,R3` super-round: with `a = 2`, each round spends two of `c` to grow `b`
by three, move two units into `d`, and drop `e` by one. -/
theorem phaseB : ∀ k b c d e,
    ((2, b, c + 2 * k, d, e + k) : Q) [fm]⊢* (2, b + 3 * k, c, d + 2 * k, e) := by
  intro k
  induction k with
  | zero =>
    intro b c d e
    rw [show c + 2 * 0 = c from by ring, show b + 3 * 0 = b from by ring,
      show d + 2 * 0 = d from by ring, show e + 0 = e from by ring]; finish
  | succ k ih =>
    intro b c d e
    rw [show c + 2 * (k + 1) = (c + 2 * k + 1) + 1 from by ring,
      show e + (k + 1) = (e + k) + 1 from by ring]
    apply stepStar_trans (step_stepStar (r1 1 b (c + 2 * k + 1) d (e + k + 1)))
    apply stepStar_trans (step_stepStar (r1 0 (b + 2) (c + 2 * k) (d + 1) (e + k + 1)))
    apply stepStar_trans (step_stepStar (r3 (b + 3) (c + 2 * k) (d + 2) (e + k)))
    apply stepStar_trans (ih (b + 3) c (d + 2) e)
    rw [show (b + 3) + 3 * k = b + 3 * (k + 1) from by ring,
      show (d + 2) + 2 * k = d + 2 * (k + 1) from by ring]; finish

/-- `R3,R2,R2` super-round: with `a = c = 0`, each round spends one unit of `b` to
move two units into `d` and grow `e` by three. -/
theorem phaseE : ∀ k d e,
    ((0, k, 0, d, e + 1) : Q) [fm]⊢* (0, 0, 0, d + 2 * k, (e + 1) + 3 * k) := by
  intro k
  induction k with
  | zero =>
    intro d e
    rw [show d + 2 * 0 = d from by ring, show (e + 1) + 3 * 0 = e + 1 from by ring]; finish
  | succ k ih =>
    intro d e
    apply stepStar_trans (step_stepStar (r3 k 0 d e))
    apply stepStar_trans (step_stepStar (r2 1 k d e))
    apply stepStar_trans (step_stepStar (r2 0 k (d + 1) (e + 2)))
    apply stepStar_trans (ih (d + 2) (e + 3))
    rw [show (d + 2) + 2 * k = d + 2 * (k + 1) from by ring,
      show (e + 3 + 1) + 3 * k = (e + 1) + 3 * (k + 1) from by ring]; finish

/-- `R4` chain: with `a = b = 0`, every unit of `d` moves two units into `c`. -/
theorem phaseF : ∀ d c e, ((0, 0, c, d, e) : Q) [fm]⊢* (0, 0, c + 2 * d, 0, e) := by
  intro d
  induction d with
  | zero => intro c e; rw [show c + 2 * 0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    apply stepStar_trans (step_stepStar (r4 c d e))
    apply stepStar_trans (ih (c + 2) e)
    rw [show (c + 2) + 2 * d = c + 2 * (d + 1) from by ring]; finish

/-! ## Canonical macro. -/

/-- Canonical advance: `(0,0,2m+2,0,m+s+2) ⊢* (0,0,16m+18,0,9m+s+11)`. -/
theorem macroStar (m s : ℕ) :
    ((0, 0, 2 * m + 2, 0, m + s + 2) : Q) [fm]⊢*
      (0, 0, 16 * m + 18, 0, 9 * m + s + 11) := by
  -- opener: R5 then R1
  rw [show m + s + 2 = (m + s + 1) + 1 from by ring]
  apply stepStar_trans (step_stepStar (r5 (2 * m + 2) (m + s + 1)))
  rw [show (2 * m + 2 : ℕ) = (2 * m + 1) + 1 from by ring]
  apply stepStar_trans (step_stepStar (r1 0 0 (2 * m + 1) 0 (m + s + 1)))
  apply stepStar_trans (step_stepStar (r3 1 (2 * m + 1) 1 (m + s)))
  -- phaseB: m rounds spending c
  rw [show (2 * m + 1 : ℕ) = 1 + 2 * m from by ring,
    show (m + s : ℕ) = s + m from by ring]
  apply stepStar_trans (phaseB m 1 1 1 s)
  -- crossover: R1 then R2
  apply stepStar_trans (step_stepStar (r1 1 (1 + 3 * m) 0 (1 + 2 * m) s))
  rw [show (1 + 3 * m) + 2 = 3 * m + 3 from by ring,
    show (1 + 2 * m) + 1 = 2 * m + 2 from by ring]
  apply stepStar_trans (step_stepStar (r2 0 (3 * m + 3) (2 * m + 2) s))
  -- phaseE: 3m+3 rounds draining b
  rw [show s + 2 = (s + 1) + 1 from by ring]
  apply stepStar_trans (phaseE (3 * m + 3) (2 * m + 3) (s + 1))
  -- phaseF: R4 chain refilling c
  rw [show (2 * m + 3) + 2 * (3 * m + 3) = 8 * m + 9 from by ring,
    show (s + 1 + 1) + 3 * (3 * m + 3) = 9 * m + s + 11 from by ring]
  apply stepStar_trans (phaseF (8 * m + 9) 0 (9 * m + s + 11))
  rw [show (0 : ℕ) + 2 * (8 * m + 9) = 16 * m + 18 from by ring]; finish

theorem macro_step (m s : ℕ) :
    ((0, 0, 2 * m + 2, 0, m + s + 2) : Q) [fm]⊢⁺
      (0, 0, 16 * m + 18, 0, 9 * m + s + 11) :=
  stepStar_stepPlus (macroStar m s) (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 2, 0, 2) : Q)) (by execute fm 2)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => ((0, 0, 2 * p.1 + 2, 0, p.1 + p.2 + 2) : Q)) (0, 0)
  rintro ⟨m, s⟩
  refine ⟨(8 * m + 8, m + s + 1), ?_⟩
  have h := macro_step m s
  refine (by refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))) <;> ring :
    ((0, 0, 16 * m + 18, 0, 9 * m + s + 11) : Q) =
      (0, 0, 2 * (8 * m + 8) + 2, 0, (8 * m + 8) + (m + s + 1) + 2)) ▸ h

end Sz23_694_unofficial_457
