import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #268: [308/15, 9/26, 35/2, 13/11, 33/7]

Vector representation:
```
 2 -1 -1  1  1  0
-1  2  0  0  0 -1
-1  0  1  1  0  0
 0  0  0  0 -1  1
 0  1  0 -1  1  0
```

This Fractran program doesn't halt.

The orbit settles into a canonical family `(0,0,c,d,c+g,0)` (all of `a,b,f` zero),
parameterized by `(g,h,D)` with `c = g+h+1`, `d = D+1`, `e = 2g+h+1 = c+g`. Each macro
step multiplies the "size" registers roughly by two: `c ↦ 2c+g+1`, `e ↦ 2e+2`,
`d ↦ d+5c+5g+2`, while the gap `g = e-c` increments by one. Concretely
`(g,h,D) ↦ (g+1, 2g+2h+1, D+10g+5h+7)`, and every register grows without bound, so the
machine runs forever. Each macro decomposes into: R4-drain of `e` into `f`; one R5;
an R1/R2 interleave (drains `c` and `f`) split by the parity of `c`; an R3/R1 pair
drain of `b`; and a final R3 drain of `a` back into `c,d`.

Author: Claude Code (Opus 4.8)
Tokens used: 140602
-/

namespace Sz23_694_unofficial_268

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+2, b, c, d+1, e+1, f⟩
  | ⟨a+1, b, c, d, e, f+1⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+1, d+1, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b+1, c, d, e+1, f⟩
  | _ => none

/-- Phase A (`R4` repeated): with `a = b = 0`, all of `e` moves into `f`. -/
theorem phaseA : ∀ n c d f, (⟨0, 0, c, d, n, f⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0, f + n⟩ := by
  intro n; induction n with
  | zero => intro c d f; rw [show f + 0 = f from by ring]; finish
  | succ n ih =>
    intro c d f
    step fm
    apply stepStar_trans (ih c d (f + 1))
    rw [show f + 1 + n = f + (n + 1) from by ring]; finish

/-- One interleave block (`R2,R1,R1`): with `b = 0`, drains two units of `c` and one of
`f`, growing `a` by three and `d,e` by two. -/
theorem blockOne : ∀ a c d e f,
    (⟨a + 1, 0, c + 2, d, e, f + 1⟩ : Q) [fm]⊢* ⟨a + 4, 0, c, d + 2, e + 2, f⟩ := by
  intro a c d e f
  step fm; step fm; step fm
  rw [show a + 2 + 2 = a + 4 from by ring]; finish

/-- Phase C1 (`R2,R1,R1` blocks repeated): `n` blocks drain `2n` from `c` and `n` from
`f`. -/
theorem blockC1 : ∀ n a c d e f,
    (⟨a + 1, 0, c + 2 * n, d, e, f + n⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * n, 0, c, d + 2 * n, e + 2 * n, f⟩ := by
  intro n; induction n with
  | zero =>
    intro a c d e f
    simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro a c d e f
    rw [show c + 2 * (n + 1) = (c + 2 * n) + 2 from by ring,
        show f + (n + 1) = (f + n) + 1 from by ring]
    apply stepStar_trans (blockOne a (c + 2 * n) d e (f + n))
    rw [show a + 4 = (a + 3) + 1 from by ring]
    apply stepStar_trans (ih (a + 3) c (d + 2) (e + 2) f)
    rw [show a + 3 + 1 + 3 * n = a + 1 + 3 * (n + 1) from by ring,
        show d + 2 + 2 * n = d + 2 * (n + 1) from by ring,
        show e + 2 + 2 * n = e + 2 * (n + 1) from by ring]; finish

/-- Phase C2 (`R2` repeated): with `c = 0`, all of `f` drains into `b` (each unit adds
two to `b` and one is taken from `a`). -/
theorem drainC2 : ∀ f a b d e,
    (⟨a + f, b, 0, d, e, f⟩ : Q) [fm]⊢* ⟨a, b + 2 * f, 0, d, e, 0⟩ := by
  intro f; induction f with
  | zero =>
    intro a b d e
    rw [show a + 0 = a from by ring, show b + 2 * 0 = b from by ring]; finish
  | succ f ih =>
    intro a b d e
    rw [show a + (f + 1) = (a + f) + 1 from by ring]
    step fm
    apply stepStar_trans (ih a (b + 2) d e)
    rw [show b + 2 + 2 * f = b + 2 * (f + 1) from by ring]; finish

/-- Phase D (`R3,R1` pairs): drains `b`, growing `a` by `b`, `d` by `2b`, `e` by `b`. -/
theorem phaseD : ∀ n a d e,
    (⟨a + 1, n, 0, d, e, 0⟩ : Q) [fm]⊢* ⟨a + 1 + n, 0, 0, d + 2 * n, e + n, 0⟩ := by
  intro n; induction n with
  | zero =>
    intro a d e
    rw [show a + 1 + 0 = a + 1 from by ring, show d + 2 * 0 = d from by ring,
        show e + 0 = e from by ring]; finish
  | succ n ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (d + 2) (e + 1))
    rw [show a + 1 + 1 + n = a + 1 + (n + 1) from by ring,
        show d + 2 + 2 * n = d + 2 * (n + 1) from by ring,
        show e + 1 + n = e + (n + 1) from by ring]; finish

/-- Phase E (`R3` repeated): with `b = f = 0`, all of `a` drains into `c` and `d`. -/
theorem phaseE : ∀ a c d e,
    (⟨a, 0, c, d, e, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + a, d + a, e, 0⟩ := by
  intro a; induction a with
  | zero =>
    intro c d e
    rw [show c + 0 = c from by ring, show d + 0 = d from by ring]; finish
  | succ a ih =>
    intro c d e
    step fm
    apply stepStar_trans (ih (c + 1) (d + 1) e)
    rw [show c + 1 + a = c + (a + 1) from by ring,
        show d + 1 + a = d + (a + 1) from by ring]; finish

/-- The canonical macro-step. -/
theorem macroStep (g h D : ℕ) :
    (⟨0, 0, g + h + 1, D + 1, 2 * g + h + 1, 0⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 3 * g + 2 * h + 3, D + 10 * g + 5 * h + 8, 4 * g + 2 * h + 4, 0⟩ := by
  -- Phase A + R5 + entry R1
  apply stepStar_stepPlus_stepPlus (phaseA (2 * g + h + 1) (g + h + 1) (D + 1) 0)
  rw [Nat.zero_add]
  step fm  -- R5
  step fm  -- entry R1
  -- now at (2, 0, g+h, D+1, 2, 2*g+h+1)
  rcases Nat.even_or_odd' (g + h) with ⟨m, hm | hm⟩
  · -- ODD: g+h = 2m, c = 2m+1 is odd
    rw [hm, show 2 * m = 0 + 2 * m from (Nat.zero_add _).symm,
        show 2 * g + h + 1 = (m + g + 1) + m from by omega]
    apply stepStar_trans (blockC1 m 1 0 (D + 1) 2 (m + g + 1))
    rw [show 1 + 1 + 3 * m = (h + 1) + (m + g + 1) from by omega]
    apply stepStar_trans (drainC2 (m + g + 1) (h + 1) 0 ((D + 1) + 2 * m) (2 + 2 * m))
    apply stepStar_trans (phaseD (0 + 2 * (m + g + 1)) h ((D + 1) + 2 * m) (2 + 2 * m))
    apply stepStar_trans (phaseE (h + 1 + (0 + 2 * (m + g + 1))) 0
      ((D + 1 + 2 * m) + 2 * (0 + 2 * (m + g + 1))) ((2 + 2 * m) + (0 + 2 * (m + g + 1))))
    rw [show 0 + (h + 1 + (0 + 2 * (m + g + 1))) = 3 * g + 2 * h + 3 from by omega,
        show D + 1 + 2 * m + 2 * (0 + 2 * (m + g + 1)) + (h + 1 + (0 + 2 * (m + g + 1)))
          = D + 10 * g + 5 * h + 8 from by omega,
        show 2 + 2 * m + (0 + 2 * (m + g + 1)) = 4 * g + 2 * h + 4 from by omega]; finish
  · -- EVEN: g+h = 2m+1, c = 2m+2 is even
    rw [hm, show 2 * m + 1 = 1 + 2 * m from by ring,
        show 2 * g + h + 1 = (m + g + 2) + m from by omega]
    apply stepStar_trans (blockC1 m 1 1 (D + 1) 2 (m + g + 2))
    -- now at (1+1+3m, 0, 1, (D+1)+2m, 2+2m, m+g+2); leftover R2,R1
    rw [show 1 + 1 + 3 * m = 3 * m + 1 + 1 from by ring]
    step fm  -- R2
    step fm  -- R1
    rw [show 3 * m + 1 + 2 = (h + 1) + (m + g + 1) from by omega]
    apply stepStar_trans (drainC2 (m + g + 1) (h + 1) 1 ((D + 1) + 2 * m + 1) (2 + 2 * m + 1))
    apply stepStar_trans (phaseD (1 + 2 * (m + g + 1)) h ((D + 1) + 2 * m + 1) (2 + 2 * m + 1))
    apply stepStar_trans (phaseE (h + 1 + (1 + 2 * (m + g + 1))) 0
      ((D + 1 + 2 * m + 1) + 2 * (1 + 2 * (m + g + 1))) ((2 + 2 * m + 1) + (1 + 2 * (m + g + 1))))
    rw [show 0 + (h + 1 + (1 + 2 * (m + g + 1))) = 3 * g + 2 * h + 3 from by omega,
        show D + 1 + 2 * m + 1 + 2 * (1 + 2 * (m + g + 1)) + (h + 1 + (1 + 2 * (m + g + 1)))
          = D + 10 * g + 5 * h + 8 from by omega,
        show 2 + 2 * m + 1 + (1 + 2 * (m + g + 1)) = 4 * g + 2 * h + 4 from by omega]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,2,3,2,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 2, 3, 2, 0⟩ : Q) := by
  execute fm 5

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ × ℕ)
    (fun p => (⟨0, 0, p.1 + p.2.1 + 1, p.2.2 + 1, 2 * p.1 + p.2.1 + 1, 0⟩ : Q)) (0, 1, 2)
  rintro ⟨g, h, D⟩
  refine ⟨(g + 1, 2 * g + 2 * h + 1, D + 10 * g + 5 * h + 7), ?_⟩
  show (⟨0, 0, g + h + 1, D + 1, 2 * g + h + 1, 0⟩ : Q) [fm]⊢⁺
    ⟨0, 0, (g + 1) + (2 * g + 2 * h + 1) + 1, (D + 10 * g + 5 * h + 7) + 1,
      2 * (g + 1) + (2 * g + 2 * h + 1) + 1, 0⟩
  rw [show (g + 1) + (2 * g + 2 * h + 1) + 1 = 3 * g + 2 * h + 3 from by ring,
      show (D + 10 * g + 5 * h + 7) + 1 = D + 10 * g + 5 * h + 8 from by ring,
      show 2 * (g + 1) + (2 * g + 2 * h + 1) + 1 = 4 * g + 2 * h + 4 from by ring]
  exact macroStep g h D

end Sz23_694_unofficial_268
