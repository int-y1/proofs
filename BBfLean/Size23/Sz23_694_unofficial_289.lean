import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #289: [35/6, 4/605, 9317/2, 3/7, 2/11]

Vector representation:
```
-1 -1  1  1  0
 2  0 -1  0 -2
-1  0  0  1  3
 0  1  0 -1  0
 1  0  0  0 -1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(m,f) = (0, 0, 0, 2m+1, f+2m+3)`. Each
canonical state runs through four phases: an `R4` transfer `(0,0,0,D,E) ⊢* (0,D,0,0,E)`,
one `R5` fill, a `b`-drain (an `R1/R2` opening followed by `(R1,R1,R2)` super-rounds that
peel `2` off `b` while feeding `c` and `d`), and a combined `c`/`a`-drain (`R2` when
`e ≥ 2`, else `R3`) that terminates exactly at the next canonical state, the totals being
forced by conservation on the measure `a + 3c`. The induced map is the clean doubling
odometer `(m,f) ↦ (2m+1, f+1)`, i.e. `(d,e) ↦ (2d+1, d+e+2)`, so `d = 2^k-1` and
`e = 2^k+k` grow without bound and the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 129588
-/

namespace Sz23_694_unofficial_289

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+2⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+3⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase 1 (`R4`): transfer register `d` into `b`. -/
theorem r4chain : ∀ n b e, (⟨0, b, 0, n, e⟩ : Q) [fm]⊢* ⟨0, b + n, 0, 0, e⟩ := by
  intro n; induction n with
  | zero => intro b e; rw [show b + 0 = b from by ring]; finish
  | succ n ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) e)
    rw [show b + (n + 1) = (b + 1) + n from by ring]; finish

/-- One `b`-drain super-round (`R1,R1,R2`): peels `2` off `b`, adds `1` to `c` and `2` to
`d`, consumes `2` of `e`. -/
theorem oneRound : ∀ b c d e, (⟨2, b + 2, c, d, e + 2⟩ : Q) [fm]⊢* ⟨2, b, c + 1, d + 2, e⟩ := by
  intro b c d e; step fm; step fm; step fm; finish

/-- `n` `b`-drain super-rounds. -/
theorem multiRound : ∀ n b c d e,
    (⟨2, b + 2 * n, c, d, e + 2 * n⟩ : Q) [fm]⊢* ⟨2, b, c + n, d + 2 * n, e⟩ := by
  intro n; induction n with
  | zero =>
    intro b c d e
    rw [show b + 2 * 0 = b from by ring, show e + 2 * 0 = e from by ring,
        show c + 0 = c from by ring, show d + 2 * 0 = d from by ring]; finish
  | succ n ih =>
    intro b c d e
    rw [show b + 2 * (n + 1) = (b + 2 * n) + 2 from by ring,
        show e + 2 * (n + 1) = (e + 2 * n) + 2 from by ring]
    apply stepStar_trans (oneRound (b + 2 * n) c d (e + 2 * n))
    have h := ih b (c + 1) (d + 2) e
    rw [show c + (n + 1) = (c + 1) + n from by ring,
        show d + 2 * (n + 1) = (d + 2) + 2 * n from by ring]
    exact h

/-- `b`-drain opener (`R1,R2`): the first round removes `1` from `b` (odd count). -/
theorem bInit : ∀ m c d e, (⟨1, 2 * m + 1, c, d, e + 2⟩ : Q) [fm]⊢* ⟨2, 2 * m, c, d + 1, e⟩ := by
  intro m c d e; step fm; step fm; finish

/-- Full `b`-drain: `(1, 2m+1, 0, 0, e+2m+2) ⊢* (2, 0, m, 2m+1, e)`. -/
theorem bDrainFull : ∀ m e, (⟨1, 2 * m + 1, 0, 0, e + 2 * m + 2⟩ : Q) [fm]⊢* ⟨2, 0, m, 2 * m + 1, e⟩ := by
  intro m e
  apply stepStar_trans (bInit m 0 0 (e + 2 * m))
  have hr := multiRound m 0 0 1 e
  rw [show (0 : ℕ) + 2 * m = 2 * m from by ring, show (0 : ℕ) + m = m from by ring,
      show 1 + 2 * m = 2 * m + 1 from by ring] at hr
  exact hr

/-- Combined `c`/`a`-drain (only `R2` and `R3` fire, `b = 0`). With measure `N = a + 3c`
strictly decreasing, and the invariant `2 ≤ a + e` guaranteeing `R3` can always refuel,
the process lands exactly on the next canonical state; the totals are forced by
conservation. -/
theorem drain : ∀ N A C D E, A + 3 * C = N → 2 ≤ A + E →
    (⟨A, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D + A + 2 * C, E + 3 * A + 4 * C⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro A C D E hN hAE
  rcases C with _ | C'
  · rcases A with _ | A'
    · rw [show D + 0 + 2 * 0 = D from by ring, show E + 3 * 0 + 4 * 0 = E from by ring]; finish
    · step fm
      have h := ih A' (by omega) A' 0 (D + 1) (E + 3) (by ring) (by omega)
      rw [show D + (A' + 1) + 2 * 0 = (D + 1) + A' + 2 * 0 from by ring,
          show E + 3 * (A' + 1) + 4 * 0 = (E + 3) + 3 * A' + 4 * 0 from by ring]
      exact h
  · rcases E with _ | _ | E''
    · rcases A with _ | A'
      · omega
      · step fm
        have h := ih (A' + 3 * (C' + 1)) (by omega) A' (C' + 1) (D + 1) 3 (by ring) (by omega)
        rw [show D + (A' + 1) + 2 * (C' + 1) = (D + 1) + A' + 2 * (C' + 1) from by ring,
            show (0 : ℕ) + 3 * (A' + 1) + 4 * (C' + 1) = 3 + 3 * A' + 4 * (C' + 1) from by ring]
        exact h
    · rcases A with _ | A'
      · omega
      · step fm
        have h := ih (A' + 3 * (C' + 1)) (by omega) A' (C' + 1) (D + 1) 4 (by ring) (by omega)
        rw [show D + (A' + 1) + 2 * (C' + 1) = (D + 1) + A' + 2 * (C' + 1) from by ring,
            show (1 : ℕ) + 3 * (A' + 1) + 4 * (C' + 1) = 4 + 3 * A' + 4 * (C' + 1) from by ring]
        exact h
    · step fm
      have h := ih ((A + 2) + 3 * C') (by omega) (A + 2) C' D E'' (by ring) (by omega)
      rw [show D + A + 2 * (C' + 1) = D + (A + 2) + 2 * C' from by ring,
          show (E'' + 2) + 3 * A + 4 * (C' + 1) = E'' + 3 * (A + 2) + 4 * C' from by ring]
      exact h

/-- Canonical family: `C(m,f) = (0, 0, 0, 2m+1, f+2m+3)`. -/
def Cf : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 0, 2 * p.1 + 1, p.2 + 2 * p.1 + 3⟩

/-- The doubling macro `C(m,f) ⊢⁺ C(2m+1, f+1)`. -/
theorem main_trans (m f : ℕ) : (Cf (m, f)) [fm]⊢⁺ Cf (2 * m + 1, f + 1) := by
  show (⟨0, 0, 0, 2 * m + 1, f + 2 * m + 3⟩ : Q) [fm]⊢⁺
    (⟨0, 0, 0, 2 * (2 * m + 1) + 1, (f + 1) + 2 * (2 * m + 1) + 3⟩ : Q)
  rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 from by ring,
      show (f + 1) + 2 * (2 * m + 1) + 3 = f + 4 * m + 6 from by ring]
  have h1 : (⟨0, 0, 0, 2 * m + 1, f + 2 * m + 3⟩ : Q) [fm]⊢* ⟨0, 2 * m + 1, 0, 0, f + 2 * m + 3⟩ := by
    have h := r4chain (2 * m + 1) 0 (f + 2 * m + 3)
    rwa [show (0 : ℕ) + (2 * m + 1) = 2 * m + 1 from by ring] at h
  apply stepStar_stepPlus_stepPlus h1
  step fm
  have h3 := bDrainFull m f
  have h4 : (⟨2, 0, m, 2 * m + 1, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, 4 * m + 3, f + 4 * m + 6⟩ := by
    have h := drain (2 + 3 * m) 2 m (2 * m + 1) f (by ring) (by omega)
    rwa [show (2 * m + 1) + 2 + 2 * m = 4 * m + 3 from by ring,
        show f + 3 * 2 + 4 * m = f + 4 * m + 6 from by ring] at h
  exact stepStar_trans h3 h4

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := Cf (0, 0)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) Cf (0, 0)
  intro i
  obtain ⟨m, f⟩ := i
  exact ⟨(2 * m + 1, f + 1), main_trans m f⟩

end Sz23_694_unofficial_289
