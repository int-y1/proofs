import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #618: [9/10, 4/21, 77/2, 5/7, 8/55]

Vector representation:
```
-1  2 -1  0  0
 2 -1  0 -1  0
-1  0  0  1  1
 0  0  1 -1  0
 3  0 -1  0 -1
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(a, 0, 0, 0, e)` with `a`
odd. Each macro-step has four phases: `R3` empties `a` into `d` and `e`
(`(a,0,0,0,e) ⊢* (0,0,0,a,e+a)`); `R4` moves `d` into `c`; then the drain
`R5,R1,R1,R1` consumes `c` four units at a time (a clean chunk
`(0,b,c+4,0,e+1) ⊢⁺ (0,b+6,c,0,e)`) with a short `c mod 4 ∈ {1,3}` tail; finally
`R3,R2` interleave to move `b` back into `a`. Writing `a = 4n+1` the state advances
to `(6n+3, 0, 0, 0, e+9n)`, and `a = 4n+3` advances to `(6n+5, 0, 0, 0, e+9n+6)`.
Both targets are odd, so `a` remains odd forever and the size register grows by a
factor `≈ 3/2` each macro-step. The machine would only halt if the `c`-drain ever
landed on `a = 0` with `c = 0` simultaneously, which requires `c ≡ 0 (mod 4)`; but
`c = a` is always odd, so this never happens and the orbit runs forever.

Author: Claude
Tokens used: 71044
-/

namespace Sz23_694_unofficial_618

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | _ => none

/-- Phase A (`R3` repeated): empty `a` into `d` and `e`. -/
theorem phaseA : ∀ a d e, ((a, 0, 0, d, e) : Q) [fm]⊢* (0, 0, 0, d + a, e + a) := by
  intro a; induction a with
  | zero => intro d e; rw [show d + 0 = d from by ring, show e + 0 = e from by ring]; finish
  | succ a ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 1) (e + 1))
    rw [show (d + 1) + a = d + (a + 1) from by ring,
      show (e + 1) + a = e + (a + 1) from by ring]; finish

/-- Phase B (`R4` repeated): move `d` into `c`. -/
theorem phaseB : ∀ d c e, ((0, 0, c, d, e) : Q) [fm]⊢* (0, 0, c + d, 0, e) := by
  intro d; induction d with
  | zero => intro c e; rw [show c + 0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) e)
    rw [show (c + 1) + d = c + (d + 1) from by ring]; finish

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
theorem tail1 : ∀ b e, ((0, b, 1, 0, e + 1) : Q) [fm]⊢* (3, b, 0, 0, e) := by
  intro b e; step fm; finish

/-- Drain tail for `c ≡ 3 (mod 4)` (`R5,R1,R1`). -/
theorem tail3 : ∀ b e, ((0, b, 3, 0, e + 1) : Q) [fm]⊢* (1, b + 4, 0, 0, e) := by
  intro b e; step fm; step fm; step fm; finish

/-- Phase D (`R3,R2` interleaved): move `b` back into `a`. -/
theorem phaseD : ∀ B a e, ((a + 1, B, 0, 0, e) : Q) [fm]⊢* (a + 1 + B, 0, 0, 0, e + B) := by
  intro B; induction B with
  | zero => intro a e; rw [show a + 1 + 0 = a + 1 from by ring, show e + 0 = e from by ring]; finish
  | succ B ih =>
    intro a e
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (e + 1))
    rw [show a + 1 + 1 + B = a + 1 + (B + 1) from by ring,
      show e + 1 + B = e + (B + 1) from by ring]; finish

/-- Canonical macro for `a = 4n+1`: `(4n+1,0,0,0,e) ⊢⁺ (6n+3,0,0,0,e+9n)`. -/
theorem macro1 : ∀ n e, ((4 * n + 1, 0, 0, 0, e) : Q) [fm]⊢⁺ (6 * n + 3, 0, 0, 0, e + 9 * n) := by
  intro n e
  step fm
  apply stepStar_trans (phaseA (4 * n) 1 (e + 1))
  rw [show 1 + 4 * n = 4 * n + 1 from by ring,
    show (e + 1) + 4 * n = (e + 3 * n + 1) + n from by ring]
  apply stepStar_trans (phaseB (4 * n + 1) 0 ((e + 3 * n + 1) + n))
  rw [show (0 : ℕ) + (4 * n + 1) = 4 * n + 1 from by ring]
  apply stepStar_trans (phaseC n 0 1 (e + 3 * n + 1))
  rw [show (0 : ℕ) + 6 * n = 6 * n from by ring]
  apply stepStar_trans (tail1 (6 * n) (e + 3 * n))
  apply stepStar_trans (phaseD (6 * n) 2 (e + 3 * n))
  rw [show 2 + 1 + 6 * n = 6 * n + 3 from by ring,
    show (e + 3 * n) + 6 * n = e + 9 * n from by ring]; finish

/-- Canonical macro for `a = 4n+3`: `(4n+3,0,0,0,e) ⊢⁺ (6n+5,0,0,0,e+9n+6)`. -/
theorem macro2 :
    ∀ n e, ((4 * n + 3, 0, 0, 0, e) : Q) [fm]⊢⁺ (6 * n + 5, 0, 0, 0, e + 9 * n + 6) := by
  intro n e
  step fm
  apply stepStar_trans (phaseA (4 * n + 2) 1 (e + 1))
  rw [show 1 + (4 * n + 2) = 4 * n + 3 from by ring,
    show (e + 1) + (4 * n + 2) = (e + 3 * n + 3) + n from by ring]
  apply stepStar_trans (phaseB (4 * n + 3) 0 ((e + 3 * n + 3) + n))
  rw [show (0 : ℕ) + (4 * n + 3) = 4 * n + 3 from by ring]
  apply stepStar_trans (phaseC n 0 3 (e + 3 * n + 3))
  rw [show (0 : ℕ) + 6 * n = 6 * n from by ring]
  apply stepStar_trans (tail3 (6 * n) (e + 3 * n + 2))
  apply stepStar_trans (phaseD (6 * n + 4) 0 (e + 3 * n + 2))
  rw [show 0 + 1 + (6 * n + 4) = 6 * n + 5 from by ring,
    show (e + 3 * n + 2) + (6 * n + 4) = e + 9 * n + 6 from by ring]; finish

/-- The machine does not halt: every odd-`a` canonical state advances to another one. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fun q => ∃ m e, q = ((2 * m + 1, 0, 0, 0, e) : Q))
  · rintro q ⟨m, e, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨(6 * n + 3, 0, 0, 0, e + 9 * n),
        ⟨3 * n + 1, e + 9 * n, by rw [show 2 * (3 * n + 1) + 1 = 6 * n + 3 from by ring]⟩, ?_⟩
      rw [show 2 * (2 * n) + 1 = 4 * n + 1 from by ring]
      exact macro1 n e
    · refine ⟨(6 * n + 5, 0, 0, 0, e + 9 * n + 6),
        ⟨3 * n + 2, e + 9 * n + 6, by rw [show 2 * (3 * n + 2) + 1 = 6 * n + 5 from by ring]⟩, ?_⟩
      rw [show 2 * (2 * n + 1) + 1 = 4 * n + 3 from by ring]
      exact macro2 n e
  · exact ⟨0, 0, rfl⟩

end Sz23_694_unofficial_618
