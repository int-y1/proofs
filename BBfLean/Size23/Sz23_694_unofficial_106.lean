import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #106: [1/6, 4/35, 25/2, 11/5, 63/11, 5/3]

Vector representation:
```
-1 -1  0  0  0
 2  0 -1 -1  0
-1  0  2  0  0
 0  0 -1  0  1
 0  2  0  1 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit returns to the canonical family `(0, 0, 0, 0, e)` with only the
last register nonzero. The reachable `e` is never divisible by `3` (it starts at
`e = 2` and each macro-step adds `2` when `e ≡ 2 (mod 3)` or `1` when `e ≡ 1
(mod 3)`), so over one full period `e` advances by `+3`, staying `≡ 2 (mod 3)`.
Every macro-step decomposes into: an `R5` phase moving `e` into `(b, d)` as
`(0,2e,0,e,0)`; a drain of `R6,R2,R1,R1` rounds removing `(3,1)` from `(b,d)`; a
short residue-specific bridge; a combined `a`/`c`/`d` drain preserving `2a+c+3d`
that lands on `(0,0,C,0,0)`; and an `R4` phase converting `C` back to `e = C`. The
size register grows on every macro-step, so the machine runs forever. (Note: had
`e` ever been `≡ 0 (mod 3)` the machine would halt, but that class is unreachable.)

Author: Claude Opus 4.8
Tokens used: 147853
-/

namespace Sz23_694_unofficial_106

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Explicit `R2` step, generic in the (possibly symbolic) leading register `a`. -/
theorem L_r2 (a c d : ℕ) : (⟨a, 0, c+1, d+1, 0⟩ : Q) [fm]⊢ ⟨a+2, 0, c, d, 0⟩ := by
  rcases a with _ | a <;> rfl

/-- Explicit `R3` step when `c = 0`. -/
theorem L_r3 (a d : ℕ) : (⟨a+1, 0, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, 0, 2, d, 0⟩ := by rfl

/-- Phase 1 (`R5` repeated): with `a = c = 0`, all of `e` moves into `b` (+2 each)
and `d` (+1 each). -/
theorem p1 : ∀ n b d, (⟨0, b, 0, d, n⟩ : Q) [fm]⊢* ⟨0, b + 2*n, 0, d + n, 0⟩ := by
  intro n; induction n with
  | zero => intro b d; rw [show b + 2*0 = b from by ring, show d + 0 = d from by ring]; finish
  | succ n ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b+2) (d+1))
    rw [show b + 2 + 2*n = b + 2*(n+1) from by ring, show d + 1 + n = d + (n+1) from by ring]
    finish

/-- One drain round (`R6,R2,R1,R1`): removes `3` from `b` and `1` from `d`. -/
theorem round (B D : ℕ) : (⟨0, B+3, 0, D+1, 0⟩ : Q) [fm]⊢* ⟨0, B, 0, D, 0⟩ := by
  rw [show B + 3 = (B+2) + 1 from by ring]
  step fm
  step fm
  rw [show B + 2 = (B+1) + 1 from by ring]
  step fm
  step fm
  finish

/-- Phase 2a: `j` drain rounds remove `3*j` from `b` and `j` from `d`. -/
theorem p2a (j B D : ℕ) : (⟨0, B + 3*j, 0, D + j, 0⟩ : Q) [fm]⊢* ⟨0, B, 0, D, 0⟩ := by
  induction j with
  | zero => rw [show B + 3*0 = B from by ring, show D + 0 = D from by ring]; finish
  | succ j ih =>
    rw [show B + 3*(j+1) = (B + 3*j) + 3 from by ring,
      show D + (j+1) = (D + j) + 1 from by ring]
    exact stepStar_trans (round (B + 3*j) (D + j)) ih

/-- Phase 3 (`R4` repeated): with `a = b = d = 0`, all of `c` moves into `e`. -/
theorem p3 : ∀ n e, (⟨0, 0, n, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e + n⟩ := by
  intro n; induction n with
  | zero => intro e; rw [show e + 0 = e from by ring]; finish
  | succ n ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e+1))
    rw [show e + 1 + n = e + (n+1) from by ring]; finish

/-- Tail base case (`d = 0`): `R3` drains `a` into `c`, conserving `2a+c`. -/
theorem tailBase : ∀ a c, (⟨a, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*a + c, 0, 0⟩ := by
  intro a; induction a with
  | zero => intro c; rw [show 2*0 + c = c from by ring]; finish
  | succ a ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c+2))
    rw [show 2*a + (c+2) = 2*(a+1) + c from by ring]; finish

/-- Tail drain: in the `b = e = 0` region, `R2`/`R3` drain `d` into `(a,c)` while
conserving `2a + c + 3d`, ending at `(0,0,2a+c+3d,0,0)`. Needs `a ≠ 0 ∨ c ≠ 0` to
avoid the dead state `(0,0,0,d,0)`. -/
theorem tail : ∀ D a c, (a ≠ 0 ∨ c ≠ 0) →
    (⟨a, 0, c, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*a + c + 3*D, 0, 0⟩ := by
  intro D; induction D with
  | zero =>
    intro a c _
    rw [show 2*a + c + 3*0 = 2*a + c from by ring]
    exact tailBase a c
  | succ D ih =>
    intro a c h
    rcases c with _ | c'
    · rcases a with _ | a'
      · simp at h
      · apply stepStar_trans (step_stepStar (L_r3 a' (D+1)))
        apply stepStar_trans (step_stepStar (L_r2 a' 1 D))
        have key := ih (a'+2) 1 (Or.inr (by omega))
        rw [show 2*(a'+1) + 0 + 3*(D+1) = 2*(a'+2) + 1 + 3*D from by ring]
        exact key
    · apply stepStar_trans (step_stepStar (L_r2 a c' D))
      have key := ih (a+2) c' (Or.inl (by omega))
      rw [show 2*a + (c'+1) + 3*(D+1) = 2*(a+2) + c' + 3*D from by ring]
      exact key

/-- Macro on the `e ≡ 2 (mod 3)` class: `(0,0,0,0,3m+2) ⊢⁺ (0,0,0,0,3m+4)`. -/
theorem macroA (m : ℕ) : (⟨0, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*m+4⟩ := by
  have hs : (⟨0, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢ ⟨0, 2, 0, 1, 3*m+1⟩ := rfl
  have h1 : (⟨0, 2, 0, 1, 3*m+1⟩ : Q) [fm]⊢* ⟨0, 6*m+4, 0, 3*m+2, 0⟩ := by
    have h := p1 (3*m+1) 2 1
    rw [show 2 + 2*(3*m+1) = 6*m+4 from by ring, show 1 + (3*m+1) = 3*m+2 from by ring] at h
    exact h
  have h2 : (⟨0, 6*m+4, 0, 3*m+2, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, m+1, 0⟩ := by
    have h := p2a (2*m+1) 1 (m+1)
    rw [show 1 + 3*(2*m+1) = 6*m+4 from by ring, show (m+1) + (2*m+1) = 3*m+2 from by ring] at h
    exact h
  have h3 : (⟨0, 1, 0, m+1, 0⟩ : Q) [fm]⊢* ⟨2, 0, 0, m, 0⟩ := by
    step fm; step fm; finish
  have h4 : (⟨2, 0, 0, m, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+4, 0, 0⟩ := by
    have h := tail m 2 0 (Or.inl (by omega))
    rw [show 2*2 + 0 + 3*m = 3*m+4 from by ring] at h
    exact h
  have h5 : (⟨0, 0, 3*m+4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*m+4⟩ := by
    have h := p3 (3*m+4) 0
    rw [Nat.zero_add] at h
    exact h
  exact step_stepStar_stepPlus hs
    (stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5))))

/-- Macro on the `e ≡ 1 (mod 3)` class: `(0,0,0,0,3m+1) ⊢⁺ (0,0,0,0,3m+2)`. -/
theorem macroB (m : ℕ) : (⟨0, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*m+2⟩ := by
  have hs : (⟨0, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢ ⟨0, 2, 0, 1, 3*m⟩ := rfl
  have h1 : (⟨0, 2, 0, 1, 3*m⟩ : Q) [fm]⊢* ⟨0, 6*m+2, 0, 3*m+1, 0⟩ := by
    have h := p1 (3*m) 2 1
    rw [show 2 + 2*(3*m) = 6*m+2 from by ring, show 1 + 3*m = 3*m+1 from by ring] at h
    exact h
  have h2 : (⟨0, 6*m+2, 0, 3*m+1, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, m+1, 0⟩ := by
    have h := p2a (2*m) 2 (m+1)
    rw [show 2 + 3*(2*m) = 6*m+2 from by ring, show (m+1) + 2*m = 3*m+1 from by ring] at h
    exact h
  have h3 : (⟨0, 2, 0, m+1, 0⟩ : Q) [fm]⊢* ⟨1, 0, 0, m, 0⟩ := by
    step fm; step fm; step fm; finish
  have h4 : (⟨1, 0, 0, m, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+2, 0, 0⟩ := by
    have h := tail m 1 0 (Or.inl (by omega))
    rw [show 2*1 + 0 + 3*m = 3*m+2 from by ring] at h
    exact h
  have h5 : (⟨0, 0, 3*m+2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*m+2⟩ := by
    have h := p3 (3*m+2) 0
    rw [Nat.zero_add] at h
    exact h
  exact step_stepStar_stepPlus hs
    (stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5))))

/-- Full period macro on the `e ≡ 2 (mod 3)` family: `e ↦ e + 3`. -/
theorem macroC (k : ℕ) : (⟨0, 0, 0, 0, 3*k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*k+5⟩ := by
  have a := macroA k
  have b := macroB (k+1)
  rw [show 3*(k+1)+1 = 3*k+4 from by ring, show 3*(k+1)+2 = 3*k+5 from by ring] at b
  exact stepPlus_trans a b

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 0, 0, 2⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun k => (⟨0, 0, 0, 0, 3*k+2⟩ : Q)) 0
    intro k
    refine ⟨k+1, ?_⟩
    rw [show 3*(k+1)+2 = 3*k+5 from by ring]
    exact macroC k
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 0, 2⟩) (by execute fm 3) key

end Sz23_694_unofficial_106
