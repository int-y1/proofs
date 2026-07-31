import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #638: [9/10, 77/2, 4/21, 5/7, 8/55]

Vector representation:
```
-1  2 -1  0  0
-1  0  0  1  1
 2 -1  0 -1  0
 0  0  1 -1  0
 3  0 -1  0 -1
```

This Fractran program does NOT halt.

## Orbit structure

This machine is the priority-flipped sibling of #618 (the `77/2` and `4/21` rules are
swapped), so the reachable orbit lives in the canonical family `(0, 0, c, 0, e)` with
`c` odd. Each macro-step has three phases: a drain of `c` four units at a time via the
`R5,R1,R1,R1` super-round `(0,b,c+4,0,e+1) ⊢⁺ (0,b+6,c,0,e)` (with a short `c mod 4 ∈
{1,3}` tail) that empties `c` into `b`; then the priority flip makes `R2` (`77/2`)
drain the leftover `a` into `d,e` before `R3,R2,R2` rounds move `b` into `d`
(`(0,B,0,D,E) ⊢* (0,0,0,D+B,E+2B)`); finally `R4` moves `d` back into `c`. Writing
`c = 4k+1` the state advances to `(0,0,6k+3,0,e+11k+2)`, and `c = 4k+3` advances to
`(0,0,6k+5,0,e+11k+8)`. Both targets are odd, so `c` stays odd forever and the size
register grows by a factor `≈ 3/2` each macro-step. The machine would only halt if the
drain landed on `c ≡ 0 (mod 4)`, which never happens because `c` remains odd; the
`e ≥ c` invariant keeps the size register large enough for every drain to complete, so
the orbit runs forever.

Author: Claude
Tokens used: 82743
-/

namespace Sz23_694_unofficial_638

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | _ => none

/-- One drain super-round (`R5,R1,R1,R1`): consume four units of `c`, add six to `b`. -/
theorem chunkStep : ∀ b c e, ((0, b, c + 4, 0, e + 1) : Q) [fm]⊢* (0, b + 6, c, 0, e) := by
  intro b c e; step fm; step fm; step fm; step fm; finish

/-- `n` drain super-rounds. -/
theorem phaseC : ∀ n b r X, ((0, b, 4 * n + r, 0, X + n) : Q) [fm]⊢* (0, b + 6 * n, r, 0, X) := by
  intro n; induction n with
  | zero =>
    intro b r X
    rw [show 4 * 0 + r = r from by ring, show X + 0 = X from by ring,
      show b + 6 * 0 = b from by ring]; finish
  | succ n ih =>
    intro b r X
    rw [show 4 * (n + 1) + r = (4 * n + r) + 4 from by ring,
      show X + (n + 1) = (X + n) + 1 from by ring]
    apply stepStar_trans (chunkStep b (4 * n + r) (X + n))
    apply stepStar_trans (ih (b + 6) r X)
    rw [show (b + 6) + 6 * n = b + 6 * (n + 1) from by ring]; finish

/-- Drain tail for `c ≡ 1 (mod 4)` (a single `R5`). -/
theorem tail1 : ∀ b e, ((0, b, 1, 0, e + 1) : Q) [fm]⊢⁺ (3, b, 0, 0, e) := by
  intro b e; step fm; finish

/-- Drain tail for `c ≡ 3 (mod 4)` (`R5,R1,R1`). -/
theorem tail3 : ∀ b e, ((0, b, 3, 0, e + 1) : Q) [fm]⊢⁺ (1, b + 4, 0, 0, e) := by
  intro b e; step fm; step fm; step fm; finish

/-- Phase E (`R2` repeated): drain `a` into `d` and `e` (with `c = 0`). -/
theorem phaseE : ∀ a B d E, ((a, B, 0, d, E) : Q) [fm]⊢* (0, B, 0, d + a, E + a) := by
  intro a; induction a with
  | zero => intro B d E; rw [show d + 0 = d from by ring, show E + 0 = E from by ring]; finish
  | succ a ih =>
    intro B d E
    step fm
    apply stepStar_trans (ih B (d + 1) (E + 1))
    rw [show (d + 1) + a = d + (a + 1) from by ring,
      show (E + 1) + a = E + (a + 1) from by ring]; finish

/-- Phase F (`R3,R2,R2` rounds): move `b` into `d`, adding two to `e` per unit. -/
theorem phaseF : ∀ B D E, ((0, B, 0, D + 1, E) : Q) [fm]⊢* (0, 0, 0, D + 1 + B, E + 2 * B) := by
  intro B; induction B with
  | zero =>
    intro D E
    rw [show D + 1 + 0 = D + 1 from by ring, show E + 2 * 0 = E from by ring]; finish
  | succ B ih =>
    intro D E
    step fm; step fm; step fm
    apply stepStar_trans (ih (D + 1) (E + 2))
    rw [show (D + 1) + 1 + B = D + 1 + (B + 1) from by ring,
      show (E + 2) + 2 * B = E + 2 * (B + 1) from by ring]; finish

/-- Phase B (`R4` repeated): move `d` into `c`. -/
theorem phaseB : ∀ d c e, ((0, 0, c, d, e) : Q) [fm]⊢* (0, 0, c + d, 0, e) := by
  intro d; induction d with
  | zero => intro c e; rw [show c + 0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) e)
    rw [show (c + 1) + d = c + (d + 1) from by ring]; finish

/-- Canonical macro for `c = 4n+1`: `(0,0,4n+1,0,(n+1)+f) ⊢⁺ (0,0,6n+3,0,12n+3+f)`. -/
theorem macro1 :
    ∀ n f, ((0, 0, 4 * n + 1, 0, (n + 1) + f) : Q) [fm]⊢⁺ (0, 0, 6 * n + 3, 0, 12 * n + 3 + f) := by
  intro n f
  rw [show (n + 1) + f = (f + 1) + n from by ring]
  apply stepStar_stepPlus_stepPlus (phaseC n 0 1 (f + 1))
  rw [show (0 : ℕ) + 6 * n = 6 * n from by ring]
  apply stepPlus_stepStar_stepPlus (tail1 (6 * n) f)
  apply stepStar_trans (phaseE 3 (6 * n) 0 f)
  apply stepStar_trans (phaseF (6 * n) 2 (f + 3))
  rw [show 2 + 1 + 6 * n = 6 * n + 3 from by ring,
    show (f + 3) + 2 * (6 * n) = f + 12 * n + 3 from by ring]
  apply stepStar_trans (phaseB (6 * n + 3) 0 (f + 12 * n + 3))
  rw [show (0 : ℕ) + (6 * n + 3) = 6 * n + 3 from by ring,
    show f + 12 * n + 3 = 12 * n + 3 + f from by ring]; finish

/-- Canonical macro for `c = 4n+3`: `(0,0,4n+3,0,(n+1)+f) ⊢⁺ (0,0,6n+5,0,12n+9+f)`. -/
theorem macro2 :
    ∀ n f, ((0, 0, 4 * n + 3, 0, (n + 1) + f) : Q) [fm]⊢⁺ (0, 0, 6 * n + 5, 0, 12 * n + 9 + f) := by
  intro n f
  rw [show (n + 1) + f = (f + 1) + n from by ring]
  apply stepStar_stepPlus_stepPlus (phaseC n 0 3 (f + 1))
  rw [show (0 : ℕ) + 6 * n = 6 * n from by ring]
  apply stepPlus_stepStar_stepPlus (tail3 (6 * n) f)
  apply stepStar_trans (phaseE 1 (6 * n + 4) 0 f)
  apply stepStar_trans (phaseF (6 * n + 4) 0 (f + 1))
  rw [show 0 + 1 + (6 * n + 4) = 6 * n + 5 from by ring,
    show (f + 1) + 2 * (6 * n + 4) = f + 12 * n + 9 from by ring]
  apply stepStar_trans (phaseB (6 * n + 5) 0 (f + 12 * n + 9))
  rw [show (0 : ℕ) + (6 * n + 5) = 6 * n + 5 from by ring,
    show f + 12 * n + 9 = 12 * n + 9 + f from by ring]; finish

/-- The machine does not halt: every odd-`c` canonical state advances to another one. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 1, 0, 1) : Q)) (by execute fm 2)
  apply progress_nonhalt (fun q => ∃ m e, q = ((0, 0, 2 * m + 1, 0, e) : Q) ∧ e ≥ 2 * m + 1)
  · rintro q ⟨m, e, rfl, he⟩
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
    · obtain ⟨f, rfl⟩ : ∃ f, e = (n + 1) + f := ⟨e - (n + 1), by omega⟩
      refine ⟨(0, 0, 6 * n + 3, 0, 12 * n + 3 + f),
        ⟨3 * n + 1, 12 * n + 3 + f, by rw [show 2 * (3 * n + 1) + 1 = 6 * n + 3 from by ring],
          by omega⟩, ?_⟩
      rw [show 2 * (2 * n) + 1 = 4 * n + 1 from by ring]
      exact macro1 n f
    · obtain ⟨f, rfl⟩ : ∃ f, e = (n + 1) + f := ⟨e - (n + 1), by omega⟩
      refine ⟨(0, 0, 6 * n + 5, 0, 12 * n + 9 + f),
        ⟨3 * n + 2, 12 * n + 9 + f, by rw [show 2 * (3 * n + 2) + 1 = 6 * n + 5 from by ring],
          by omega⟩, ?_⟩
      rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 from by ring]
      exact macro2 n f
  · exact ⟨0, 1, rfl, by omega⟩

end Sz23_694_unofficial_638
