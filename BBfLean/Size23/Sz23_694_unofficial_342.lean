import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #342: [4/15, 99/14, 275/2, 49/11, 2/5]

Vector representation:
```
 2 -1 -1  0  0
-1  2  0 -1  1
-1  0  2  0  1
 0  0  0  2 -1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, C, 0, E)` (registers
`a`, `b`, `d` empty). A previous look at the raw `c`-values alone gives a
Collatz-looking ratio near `8`; but on the pair `(C, E)` the machine advances by a
clean affine map `E ↦ 8·E + 1`, `C ↦ C + 8·E + 1`, so both registers grow without
bound and the machine runs forever. Each macro-step decomposes into: an `R4` chain
moving `e` into `d` (`d = 2E`), an `R5` opener, an `R2,R1,R1` super-round consuming
`c`, an `R2` drain of `d`, an `R3,R1,R1` super-round draining `b`, and a final `R3`
escalator refilling `c`. The internal path depends on the parity of `C`, so the
canonical states are split into an even family `(0,0,2g+2p+2,0,2g+p+1)` and an odd
family `(0,0,2g+2p+3,0,2g+p+2)`, each parameterized additively by `(g, p) ∈ ℕ²`;
the two families map into each other, covering every reachable canonical state.

Author: Claude
Tokens used: 198847
-/

namespace Sz23_694_unofficial_342

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas (each fires the indicated match arm). -/

theorem r1 : ∀ a b c d e, ((a, b+1, c+1, d, e) : Q) [fm]⊢ (a+2, b, c, d, e) :=
  fun _ _ _ _ _ => rfl
theorem r2 : ∀ a b d e, ((a+1, b, 0, d+1, e) : Q) [fm]⊢ (a, b+2, 0, d, e+1) := by
  intro a b d e; rcases b with _ | b <;> rfl
theorem r2b : ∀ a c d e, ((a+1, 0, c, d+1, e) : Q) [fm]⊢ (a, 2, c, d, e+1) :=
  fun _ _ _ _ => rfl
theorem r3 : ∀ a b e, ((a+1, b, 0, 0, e) : Q) [fm]⊢ (a, b, 2, 0, e+1) := by
  intro a b e; rcases b with _ | b <;> rfl
theorem r3' : ∀ a c e, ((a+1, 0, c, 0, e) : Q) [fm]⊢ (a, 0, c+2, 0, e+1) :=
  fun _ _ _ => rfl
theorem r4 : ∀ c d k, ((0, 0, c, d, k+1) : Q) [fm]⊢ (0, 0, c, d+2, k) := by
  intro c d k; rcases c with _ | c <;> rcases d with _ | d <;> rfl
theorem r5 : ∀ c d, ((0, 0, c+1, d, 0) : Q) [fm]⊢ (1, 0, c, d, 0) := by
  intro c d; rcases d with _ | d <;> rfl

/-! ## Phase lemmas. -/

/-- `R4` chain: with `a = b = 0`, every unit of `e` moves two units into `d`. -/
theorem phaseA : ∀ c k d, ((0, 0, c, d, k) : Q) [fm]⊢* (0, 0, c, d + 2 * k, 0) := by
  intro c k
  induction k with
  | zero => intro d; rw [show d + 2 * 0 = d from by ring]; finish
  | succ k ih =>
    intro d
    apply stepStar_trans (step_stepStar (r4 c d k))
    apply stepStar_trans (ih (d + 2))
    rw [show (d + 2) + 2 * k = d + 2 * (k + 1) from by ring]; finish

/-- `R2,R1,R1` super-round: each round spends one unit of `d` to consume two of `c`
and grow `a` by three. -/
theorem phaseB : ∀ k a c d e,
    ((a + 1, 0, c + 2 * k, d + k, e) : Q) [fm]⊢* (a + 1 + 3 * k, 0, c, d, e + k) := by
  intro k
  induction k with
  | zero =>
    intro a c d e
    rw [show c + 2 * 0 = c from by ring, show d + 0 = d from by ring,
      show a + 1 + 3 * 0 = a + 1 from by ring, show e + 0 = e from by ring]; finish
  | succ k ih =>
    intro a c d e
    rw [show c + 2 * (k + 1) = (c + 2 * k + 1) + 1 from by ring,
      show d + (k + 1) = (d + k) + 1 from by ring]
    apply stepStar_trans (step_stepStar (r2b a ((c + 2 * k + 1) + 1) (d + k) e))
    apply stepStar_trans (step_stepStar (r1 a 1 (c + 2 * k + 1) (d + k) (e + 1)))
    apply stepStar_trans (step_stepStar (r1 (a + 2) 0 (c + 2 * k) (d + k) (e + 1)))
    apply stepStar_trans (ih (a + 3) c d (e + 1))
    rw [show (a + 3) + 1 + 3 * k = a + 1 + 3 * (k + 1) from by ring,
      show (e + 1) + k = e + (k + 1) from by ring]; finish

/-- `R2` drain: with `c = 0`, every unit of `d` moves two units into `b`. -/
theorem phaseC : ∀ k a b d e,
    ((a + k, b, 0, d + k, e) : Q) [fm]⊢* (a, b + 2 * k, 0, d, e + k) := by
  intro k
  induction k with
  | zero =>
    intro a b d e
    rw [show a + 0 = a from by ring, show d + 0 = d from by ring,
      show b + 2 * 0 = b from by ring, show e + 0 = e from by ring]; finish
  | succ k ih =>
    intro a b d e
    rw [show a + (k + 1) = (a + k) + 1 from by ring,
      show d + (k + 1) = (d + k) + 1 from by ring]
    apply stepStar_trans (step_stepStar (r2 (a + k) b (d + k) e))
    apply stepStar_trans (ih a (b + 2) d (e + 1))
    rw [show (b + 2) + 2 * k = b + 2 * (k + 1) from by ring,
      show (e + 1) + k = e + (k + 1) from by ring]; finish

/-- `R3,R1,R1` super-round: with `c = d = 0`, each round spends two units of `b` to
grow `a` by three. -/
theorem phaseD : ∀ k a b e,
    ((a + 1, b + 2 * k, 0, 0, e) : Q) [fm]⊢* (a + 1 + 3 * k, b, 0, 0, e + k) := by
  intro k
  induction k with
  | zero =>
    intro a b e
    rw [show b + 2 * 0 = b from by ring, show a + 1 + 3 * 0 = a + 1 from by ring,
      show e + 0 = e from by ring]; finish
  | succ k ih =>
    intro a b e
    rw [show b + 2 * (k + 1) = (b + 2 * k) + 1 + 1 from by ring]
    apply stepStar_trans (step_stepStar (r3 a ((b + 2 * k) + 1 + 1) e))
    apply stepStar_trans (step_stepStar (r1 a ((b + 2 * k) + 1) 1 0 (e + 1)))
    apply stepStar_trans (step_stepStar (r1 (a + 2) (b + 2 * k) 0 0 (e + 1)))
    apply stepStar_trans (ih (a + 3) b (e + 1))
    rw [show (a + 3) + 1 + 3 * k = a + 1 + 3 * (k + 1) from by ring,
      show (e + 1) + k = e + (k + 1) from by ring]; finish

/-- `R3` escalator: with `b = d = 0`, every unit of `a` grows `c` by two. -/
theorem phaseE : ∀ k a c e,
    ((a + k, 0, c, 0, e) : Q) [fm]⊢* (a, 0, c + 2 * k, 0, e + k) := by
  intro k
  induction k with
  | zero =>
    intro a c e
    rw [show a + 0 = a from by ring, show c + 2 * 0 = c from by ring,
      show e + 0 = e from by ring]; finish
  | succ k ih =>
    intro a c e
    rw [show a + (k + 1) = (a + k) + 1 from by ring]
    apply stepStar_trans (step_stepStar (r3' (a + k) c e))
    apply stepStar_trans (ih a (c + 2) (e + 1))
    rw [show (c + 2) + 2 * k = c + 2 * (k + 1) from by ring,
      show (e + 1) + k = e + (k + 1) from by ring]; finish

/-! ## Canonical macros. -/

/-- Even canonical advance: `(0,0,2g+2p+2,0,2g+p+1) ⊢* (0,0,18g+10p+11,0,16g+8p+9)`. -/
theorem macroEvenStar (g p : ℕ) :
    ((0, 0, 2 * g + 2 * p + 2, 0, 2 * g + p + 1) : Q) [fm]⊢*
      (0, 0, 18 * g + 10 * p + 11, 0, 16 * g + 8 * p + 9) := by
  apply stepStar_trans (phaseA (2 * g + 2 * p + 2) (2 * g + p + 1) 0)
  rw [show (0 : ℕ) + 2 * (2 * g + p + 1) = 4 * g + 2 * p + 2 from by ring]
  apply stepStar_trans (step_stepStar (r5 (2 * g + 2 * p + 1) (4 * g + 2 * p + 2)))
  rw [show (2 * g + 2 * p + 1 : ℕ) = 1 + 2 * (g + p) from by ring,
    show (4 * g + 2 * p + 2 : ℕ) = (3 * g + p + 2) + (g + p) from by ring]
  apply stepStar_trans (phaseB (g + p) 0 1 (3 * g + p + 2) 0)
  rw [show (0 : ℕ) + 1 + 3 * (g + p) = 3 * g + 3 * p + 1 from by ring,
    show (0 : ℕ) + (g + p) = g + p from by ring]
  apply stepStar_trans (step_stepStar (r2b (3 * g + 3 * p) 1 (3 * g + p + 1) (g + p)))
  apply stepStar_trans (step_stepStar (r1 (3 * g + 3 * p) 1 0 (3 * g + p + 1) (g + p + 1)))
  apply stepStar_trans (step_stepStar (r2 (3 * g + 3 * p + 1) 1 (3 * g + p) (g + p + 1)))
  rw [show (3 * g + p : ℕ) = 0 + (3 * g + p) from by ring,
    show (3 * g + 3 * p + 1 : ℕ) = (2 * p + 1) + (3 * g + p) from by ring]
  apply stepStar_trans (phaseC (3 * g + p) (2 * p + 1) 3 0 (g + p + 2))
  rw [show 3 + 2 * (3 * g + p) = 6 * g + 2 * p + 3 from by ring,
    show (g + p + 2) + (3 * g + p) = 4 * g + 2 * p + 2 from by ring]
  rw [show (6 * g + 2 * p + 3 : ℕ) = 1 + 2 * (3 * g + p + 1) from by ring]
  apply stepStar_trans (phaseD (3 * g + p + 1) (2 * p) 1 (4 * g + 2 * p + 2))
  rw [show 2 * p + 1 + 3 * (3 * g + p + 1) = 9 * g + 5 * p + 4 from by ring,
    show (4 * g + 2 * p + 2) + (3 * g + p + 1) = 7 * g + 3 * p + 3 from by ring]
  apply stepStar_trans (step_stepStar (r3 (9 * g + 5 * p + 3) 1 (7 * g + 3 * p + 3)))
  apply stepStar_trans (step_stepStar (r1 (9 * g + 5 * p + 3) 0 1 0 (7 * g + 3 * p + 4)))
  rw [show (9 * g + 5 * p + 5 : ℕ) = 0 + (9 * g + 5 * p + 5) from by ring]
  apply stepStar_trans (phaseE (9 * g + 5 * p + 5) 0 1 (7 * g + 3 * p + 4))
  rw [show 1 + 2 * (9 * g + 5 * p + 5) = 18 * g + 10 * p + 11 from by ring,
    show (7 * g + 3 * p + 4) + (9 * g + 5 * p + 5) = 16 * g + 8 * p + 9 from by ring]; finish

/-- Odd canonical advance: `(0,0,2g+2p+3,0,2g+p+2) ⊢* (0,0,18g+10p+20,0,16g+8p+17)`. -/
theorem macroOddStar (g p : ℕ) :
    ((0, 0, 2 * g + 2 * p + 3, 0, 2 * g + p + 2) : Q) [fm]⊢*
      (0, 0, 18 * g + 10 * p + 20, 0, 16 * g + 8 * p + 17) := by
  apply stepStar_trans (phaseA (2 * g + 2 * p + 3) (2 * g + p + 2) 0)
  rw [show (0 : ℕ) + 2 * (2 * g + p + 2) = 4 * g + 2 * p + 4 from by ring]
  apply stepStar_trans (step_stepStar (r5 (2 * g + 2 * p + 2) (4 * g + 2 * p + 4)))
  rw [show (2 * g + 2 * p + 2 : ℕ) = 0 + 2 * (g + p + 1) from by ring,
    show (4 * g + 2 * p + 4 : ℕ) = (3 * g + p + 3) + (g + p + 1) from by ring]
  apply stepStar_trans (phaseB (g + p + 1) 0 0 (3 * g + p + 3) 0)
  rw [show (0 : ℕ) + 1 + 3 * (g + p + 1) = 3 * g + 3 * p + 4 from by ring,
    show (0 : ℕ) + (g + p + 1) = g + p + 1 from by ring]
  rw [show (3 * g + p + 3 : ℕ) = 0 + (3 * g + p + 3) from by ring,
    show (3 * g + 3 * p + 4 : ℕ) = (2 * p + 1) + (3 * g + p + 3) from by ring]
  apply stepStar_trans (phaseC (3 * g + p + 3) (2 * p + 1) 0 0 (g + p + 1))
  rw [show 0 + 2 * (3 * g + p + 3) = 6 * g + 2 * p + 6 from by ring,
    show (g + p + 1) + (3 * g + p + 3) = 4 * g + 2 * p + 4 from by ring]
  rw [show (6 * g + 2 * p + 6 : ℕ) = 0 + 2 * (3 * g + p + 3) from by ring]
  apply stepStar_trans (phaseD (3 * g + p + 3) (2 * p) 0 (4 * g + 2 * p + 4))
  rw [show 2 * p + 1 + 3 * (3 * g + p + 3) = 9 * g + 5 * p + 10 from by ring,
    show (4 * g + 2 * p + 4) + (3 * g + p + 3) = 7 * g + 3 * p + 7 from by ring]
  rw [show (9 * g + 5 * p + 10 : ℕ) = 0 + (9 * g + 5 * p + 10) from by ring]
  apply stepStar_trans (phaseE (9 * g + 5 * p + 10) 0 0 (7 * g + 3 * p + 7))
  rw [show 0 + 2 * (9 * g + 5 * p + 10) = 18 * g + 10 * p + 20 from by ring,
    show (7 * g + 3 * p + 7) + (9 * g + 5 * p + 10) = 16 * g + 8 * p + 17 from by ring]; finish

theorem macroEven (g p : ℕ) :
    ((0, 0, 2 * g + 2 * p + 2, 0, 2 * g + p + 1) : Q) [fm]⊢⁺
      (0, 0, 18 * g + 10 * p + 11, 0, 16 * g + 8 * p + 9) :=
  stepStar_stepPlus (macroEvenStar g p) (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem macroOdd (g p : ℕ) :
    ((0, 0, 2 * g + 2 * p + 3, 0, 2 * g + p + 2) : Q) [fm]⊢⁺
      (0, 0, 18 * g + 10 * p + 20, 0, 16 * g + 8 * p + 17) :=
  stepStar_stepPlus (macroOddStar g p) (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 2, 0, 1) : Q)) (by execute fm 1)
  apply progress_nonhalt (fun q => (∃ g p, q = ((0, 0, 2 * g + 2 * p + 2, 0, 2 * g + p + 1) : Q)) ∨
    (∃ g p, q = ((0, 0, 2 * g + 2 * p + 3, 0, 2 * g + p + 2) : Q)))
  · rintro q (⟨g, p, rfl⟩ | ⟨g, p, rfl⟩)
    · refine ⟨(0, 0, 18 * g + 10 * p + 11, 0, 16 * g + 8 * p + 9),
        Or.inr ⟨7 * g + 3 * p + 3, 2 * g + 2 * p + 1, ?_⟩, macroEven g p⟩
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))) <;> ring
    · refine ⟨(0, 0, 18 * g + 10 * p + 20, 0, 16 * g + 8 * p + 17),
        Or.inl ⟨7 * g + 3 * p + 7, 2 * g + 2 * p + 2, ?_⟩, macroOdd g p⟩
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))) <;> ring
  · exact Or.inl ⟨0, 0, rfl⟩

end Sz23_694_unofficial_342
