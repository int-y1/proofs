import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #124: [1/90, 21/2, 8/77, 15/7, 22/3]

Vector representation:
```
-1 -2 -1  0  0
-1  1  0  1  0
 3  0  0 -1 -1
 0  1  1 -1  0
 1 -1  0  0  1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, n, 0, n, 0)` (registers
`a`, `c`, `e` empty and `b = d = n`), reached from `c₀` after one step at `n = 1`.
The linear quantity `b + e - 2*c - d` is invariant (value `0`), and the canonical
index `n` advances as a clean odometer through the numbers not divisible by `3`:
`1, 2, 4, 5, 7, 8, 10, 11, …`. Writing `n = 3k+1` or `n = 3k+2`, every canonical
state steps to the next one — `3k+1 ↦ 3k+2` and `3k+2 ↦ 3(k+1)+1` — so `n` grows
without bound and the machine runs forever. Each macro-step decomposes into an
`R4` transfer chain, an `R5,R1` pair chain, a residue-specific prologue and drain
(`R2,R3,R1` super-rounds), and a shared `R3,R2,R2,R2` tail escalator.

Author: Claude Opus 4.8
Tokens used: 156233
-/

namespace Sz23_694_unofficial_124

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | _ => none

/-- Transfer chain (`R4` repeated): with `a = e = 0`, all of `d` moves into `b`
and `c`. -/
theorem phaseA : ∀ m b c, (⟨0, b, c, m, 0⟩ : Q) [fm]⊢* ⟨0, b + m, c + m, 0, 0⟩ := by
  intro m
  induction m with
  | zero => intro b c; rw [show b + 0 = b from by ring, show c + 0 = c from by ring]; finish
  | succ m ih =>
    intro b c
    step fm
    apply stepStar_trans (ih (b + 1) (c + 1))
    rw [show b + (m + 1) = (b + 1) + m from by ring, show c + (m + 1) = (c + 1) + m from by ring]
    finish

/-- Pair chain (`R5,R1` repeated): each round drains `3` from `b`, `1` from `c`,
and adds `1` to `e`. -/
theorem phaseB : ∀ j b0 c0 e, (⟨0, b0 + 3 * j, c0 + j, 0, e⟩ : Q) [fm]⊢* ⟨0, b0, c0, 0, e + j⟩ := by
  intro j
  induction j with
  | zero =>
    intro b0 c0 e
    rw [show b0 + 3 * 0 = b0 from by ring, show c0 + 0 = c0 from by ring,
        show e + 0 = e from by ring]
    finish
  | succ j ih =>
    intro b0 c0 e
    rw [show b0 + 3 * (j + 1) = (b0 + 3 * j) + 3 from by ring,
        show c0 + (j + 1) = (c0 + j) + 1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih b0 c0 (e + 1))
    rw [show e + (j + 1) = (e + 1) + j from by ring]
    finish

/-- Tail escalator (`R3,R2,R2,R2` repeated): with `c = 0`, every unit of `e` adds
`3` to `b` and `2` to `d`, ending with `e = 0`. -/
theorem phaseD : ∀ E B D, (⟨0, B, 0, D + 1, E⟩ : Q) [fm]⊢* ⟨0, B + 3 * E, 0, D + 1 + 2 * E, 0⟩ := by
  intro E
  induction E with
  | zero =>
    intro B D
    rw [show B + 3 * 0 = B from by ring, show D + 1 + 2 * 0 = D + 1 from by ring]
    finish
  | succ E ih =>
    intro B D
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (B + 3) (D + 2))
    rw [show B + 3 * (E + 1) = (B + 3) + 3 * E from by ring,
        show D + 1 + 2 * (E + 1) = (D + 2) + 1 + 2 * E from by ring]
    finish

/-- Residue-`1` prologue (`R5,R2,R3,R1`). -/
theorem prologue1 : ∀ s E, (⟨0, 2, s + 1, 0, E⟩ : Q) [fm]⊢⁺ ⟨2, 0, s, 0, E⟩ := by
  intro s E
  step fm; step fm; step fm; step fm; finish

/-- Residue-`2` prologue (`R5,R2,R3,R2,R1`). -/
theorem prologue2 : ∀ s E, (⟨0, 1, s + 1, 0, E⟩ : Q) [fm]⊢⁺ ⟨1, 0, s, 1, E⟩ := by
  intro s E
  step fm; step fm; step fm; step fm; step fm; finish

/-- Residue-`1` drain super-round (`R2,R2,R3,R1`): each round moves one unit of `c`
into `d` and consumes one unit of `e`. -/
theorem cmid1 : ∀ i c0 d0 e0, (⟨2, 0, c0 + i, d0, e0 + i⟩ : Q) [fm]⊢* ⟨2, 0, c0, d0 + i, e0⟩ := by
  intro i
  induction i with
  | zero =>
    intro c0 d0 e0
    rw [show c0 + 0 = c0 from by ring, show e0 + 0 = e0 from by ring, show d0 + 0 = d0 from by ring]
    finish
  | succ i ih =>
    intro c0 d0 e0
    rw [show c0 + (i + 1) = (c0 + i) + 1 from by ring, show e0 + (i + 1) = (e0 + i) + 1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih c0 (d0 + 1) e0)
    rw [show d0 + (i + 1) = (d0 + 1) + i from by ring]
    finish

/-- Residue-`2` drain super-round (`R2,R3,R2,R1`): each round moves one unit of `c`
into `d` and consumes one unit of `e`. -/
theorem cmid2 : ∀ i c0 d0 e0, (⟨1, 0, c0 + i, d0, e0 + i⟩ : Q) [fm]⊢* ⟨1, 0, c0, d0 + i, e0⟩ := by
  intro i
  induction i with
  | zero =>
    intro c0 d0 e0
    rw [show c0 + 0 = c0 from by ring, show e0 + 0 = e0 from by ring, show d0 + 0 = d0 from by ring]
    finish
  | succ i ih =>
    intro c0 d0 e0
    rw [show c0 + (i + 1) = (c0 + i) + 1 from by ring, show e0 + (i + 1) = (e0 + i) + 1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih c0 (d0 + 1) e0)
    rw [show d0 + (i + 1) = (d0 + 1) + i from by ring]
    finish

/-- Residue-`1` bridge (`R2,R2`) into the tail escalator. -/
theorem bridge1 : ∀ d e, (⟨2, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 2, 0, d + 2, e⟩ := by
  intro d e
  step fm; step fm; finish

/-- Residue-`2` bridge (`R2`) into the tail escalator. -/
theorem bridge2 : ∀ d e, (⟨1, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 1, 0, d + 1, e⟩ := by
  intro d e
  step fm; finish

/-- Canonical advance for `n = 3k+1`: `(0,3k+1,0,3k+1,0) ⊢⁺ (0,3k+2,0,3k+2,0)`. -/
theorem macro1 (k : ℕ) :
    (⟨0, 3 * k + 1, 0, 3 * k + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3 * k + 2, 0, 3 * k + 2, 0⟩ := by
  have hA : (⟨0, 3 * k + 1, 0, 3 * k + 1, 0⟩ : Q) [fm]⊢* ⟨0, 6 * k + 2, 3 * k + 1, 0, 0⟩ := by
    have h := phaseA (3 * k + 1) (3 * k + 1) 0
    rw [show (3 * k + 1) + (3 * k + 1) = 6 * k + 2 from by ring,
        show (0 : ℕ) + (3 * k + 1) = 3 * k + 1 from by ring] at h
    exact h
  have hB : (⟨0, 6 * k + 2, 3 * k + 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 2, k + 1, 0, 2 * k⟩ := by
    have h := phaseB (2 * k) 2 (k + 1) 0
    rw [show 2 + 3 * (2 * k) = 6 * k + 2 from by ring,
        show (k + 1) + 2 * k = 3 * k + 1 from by ring,
        show (0 : ℕ) + 2 * k = 2 * k from by ring] at h
    exact h
  have hC : (⟨2, 0, k, 0, 2 * k⟩ : Q) [fm]⊢* ⟨2, 0, 0, k, k⟩ := by
    have h := cmid1 k 0 0 k
    rw [show (0 : ℕ) + k = k from by ring, show k + k = 2 * k from by ring] at h
    exact h
  have hD : (⟨0, 2, 0, k + 2, k⟩ : Q) [fm]⊢* ⟨0, 3 * k + 2, 0, 3 * k + 2, 0⟩ := by
    have h := phaseD k 2 (k + 1)
    rw [show (k + 1) + 1 + 2 * k = 3 * k + 2 from by ring,
        show (k + 1) + 1 = k + 2 from by ring,
        show 2 + 3 * k = 3 * k + 2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans hA hB)
    (stepPlus_stepStar_stepPlus (prologue1 k (2 * k))
      (stepStar_trans hC (stepStar_trans (bridge1 k k) hD)))

/-- Canonical advance for `n = 3k+2`: `(0,3k+2,0,3k+2,0) ⊢⁺ (0,3(k+1)+1,0,3(k+1)+1,0)`. -/
theorem macro2 (k : ℕ) :
    (⟨0, 3 * k + 2, 0, 3 * k + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3 * k + 4, 0, 3 * k + 4, 0⟩ := by
  have hA : (⟨0, 3 * k + 2, 0, 3 * k + 2, 0⟩ : Q) [fm]⊢* ⟨0, 6 * k + 4, 3 * k + 2, 0, 0⟩ := by
    have h := phaseA (3 * k + 2) (3 * k + 2) 0
    rw [show (3 * k + 2) + (3 * k + 2) = 6 * k + 4 from by ring,
        show (0 : ℕ) + (3 * k + 2) = 3 * k + 2 from by ring] at h
    exact h
  have hB : (⟨0, 6 * k + 4, 3 * k + 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 1, k + 1, 0, 2 * k + 1⟩ := by
    have h := phaseB (2 * k + 1) 1 (k + 1) 0
    rw [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
        show (k + 1) + (2 * k + 1) = 3 * k + 2 from by ring,
        show (0 : ℕ) + (2 * k + 1) = 2 * k + 1 from by ring] at h
    exact h
  have hC : (⟨1, 0, k, 1, 2 * k + 1⟩ : Q) [fm]⊢* ⟨1, 0, 0, k + 1, k + 1⟩ := by
    have h := cmid2 k 0 1 (k + 1)
    rw [show (0 : ℕ) + k = k from by ring, show (k + 1) + k = 2 * k + 1 from by ring,
        show 1 + k = k + 1 from by ring] at h
    exact h
  have hBr : (⟨1, 0, 0, k + 1, k + 1⟩ : Q) [fm]⊢* ⟨0, 1, 0, k + 2, k + 1⟩ := by
    have h := bridge2 (k + 1) (k + 1)
    rw [show (k + 1) + 1 = k + 2 from by ring] at h
    exact h
  have hD : (⟨0, 1, 0, k + 2, k + 1⟩ : Q) [fm]⊢* ⟨0, 3 * k + 4, 0, 3 * k + 4, 0⟩ := by
    have h := phaseD (k + 1) 1 (k + 1)
    rw [show (k + 1) + 1 + 2 * (k + 1) = 3 * k + 4 from by ring,
        show (k + 1) + 1 = k + 2 from by ring,
        show 1 + 3 * (k + 1) = 3 * k + 4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans hA hB)
    (stepPlus_stepStar_stepPlus (prologue2 k (2 * k + 1))
      (stepStar_trans hC (stepStar_trans hBr hD)))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 1, 0, 1, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt (P := fun q ↦
    (∃ k, q = (⟨0, 3 * k + 1, 0, 3 * k + 1, 0⟩ : Q)) ∨
    (∃ k, q = (⟨0, 3 * k + 2, 0, 3 * k + 2, 0⟩ : Q)))
  · rintro q (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨⟨0, 3 * k + 2, 0, 3 * k + 2, 0⟩, Or.inr ⟨k, rfl⟩, macro1 k⟩
    · exact ⟨⟨0, 3 * (k + 1) + 1, 0, 3 * (k + 1) + 1, 0⟩, Or.inl ⟨k + 1, rfl⟩, macro2 k⟩
  · exact Or.inl ⟨0, rfl⟩

end Sz23_694_unofficial_124
