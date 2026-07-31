import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #119: [1/6, 9/35, 25/3, 44/5, 7/11, 5/2]

Vector representation:
```
-1 -1  0  0  0
 0  2 -1 -1  0
 0 -1  2  0  0
 2  0 -1  0  1
 0  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(m) = (0, 0, 3m+1, 0, 0)`. From a
canonical state `(0,0,c,0,0)` the machine runs an `R4` chain `(0,0,c,0,0) ⊢* (2c,0,0,0,c)`,
an `R5` fill `⊢* (2c,0,0,c,0)`, an `R6/R2/R1/R1` block drain that peels `(3,1)` off
`(a,d)`, a short residue-specific bridge, and a final `R2/R3` drain that conserves the
quantity `2b+c+3d` and lands back on canonical form. The induced map is a clean odometer:
`c ↦ c+1` when `c ≡ 1 (mod 3)` and `c ↦ c+2` when `c ≡ 2 (mod 3)` (a `c ≡ 0 (mod 3)`
state would halt, but the orbit starts at `c = 1` and stays in the residue classes `1`
and `2`), so `c` runs monotonically through every natural not divisible by 3 and the
machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 125747
-/

namespace Sz23_694_unofficial_119

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- `R4` chain: convert all of `c` into `a` (2 each) and `e` (1 each). -/
theorem r4chain : ∀ n a e, (⟨a, 0, n, 0, e⟩ : Q) [fm]⊢* ⟨a + 2 * n, 0, 0, 0, e + n⟩ := by
  intro n; induction n with
  | zero => intro a e; rw [show a + 2 * 0 = a from by ring, show e + 0 = e from by ring]; exists 0
  | succ n ih =>
    intro a e
    step fm
    apply stepStar_trans (ih (a + 2) (e + 1))
    rw [show (a + 2) + 2 * n = a + 2 * (n + 1) from by ring,
        show (e + 1) + n = e + (n + 1) from by ring]; finish

/-- `R5` chain: convert all of `e` into `d`. -/
theorem r5chain : ∀ n a d, (⟨a, 0, 0, d, n⟩ : Q) [fm]⊢* ⟨a, 0, 0, d + n, 0⟩ := by
  intro n; induction n with
  | zero => intro a d; rw [show d + 0 = d from by ring]; exists 0
  | succ n ih =>
    intro a d
    step fm
    apply stepStar_trans (ih a (d + 1))
    rw [show (d + 1) + n = d + (n + 1) from by ring]; finish

/-- `R3` chain: with `a = d = 0`, drain `b` into `c` (2 each). -/
theorem r3chain : ∀ b c, (⟨0, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * b, 0, 0⟩ := by
  intro b; induction b with
  | zero => intro c; rw [show c + 2 * 0 = c from by ring]; exists 0
  | succ b ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c + 2))
    rw [show (c + 2) + 2 * b = c + 2 * (b + 1) from by ring]; finish

/-- One drain block (`R6/R2/R1/R1`): removes 3 from `a` and 1 from `d`. -/
theorem oneBlock : ∀ a d, (⟨a + 3, 0, 0, d + 1, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0⟩ := by
  intro a d; step fm; step fm; step fm; step fm; finish

/-- Block drain: `k` blocks off `(a,d)`. -/
theorem blockChain : ∀ k a d, (⟨a + 3 * k, 0, 0, d + k, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a d; rw [show a + 3 * 0 = a from by ring, show d + 0 = d from by ring]; exists 0
  | succ k ih =>
    intro a d
    rw [show a + 3 * (k + 1) = (a + 3 * k) + 3 from by ring,
        show d + (k + 1) = (d + k) + 1 from by ring]
    exact stepStar_trans (oneBlock (a + 3 * k) (d + k)) (ih a d)

/-- The final `R2/R3` drain conserving `N = 2b + c + 3d`, landing on `(0,0,N,0,0)`. -/
theorem drainN : ∀ M N b c d, 3 * d + b = M → 2 * b + c + 3 * d = N →
    (0 < c ∨ 0 < b ∨ d = 0) → (⟨0, b, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, N, 0, 0⟩ := by
  intro M; induction' M using Nat.strongRecOn with M ih
  intro N b c d hM hN hpre
  rcases d with _ | d
  · have h := r3chain b c
    rw [show c + 2 * b = N from by omega] at h; exact h
  · rcases c with _ | c
    · rcases b with _ | b
      · exfalso; omega
      · step fm
        exact ih (3 * (d + 1) + b) (by omega) N b 2 (d + 1) rfl (by omega) (by omega)
    · step fm
      exact ih (3 * d + (b + 2)) (by omega) N (b + 2) c d rfl (by omega) (by omega)

/-- Bridge for `c ≡ 1 (mod 3)`: `(2,0,0,m+1,0) ⊢* (0,0,2,m,0)`. -/
theorem tail1 : ∀ m, (⟨2, 0, 0, m + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, m, 0⟩ := by
  intro m; step fm; step fm; step fm; step fm; finish

/-- Bridge for `c ≡ 2 (mod 3)`: `(1,0,0,m+1,0) ⊢* (0,1,2,m,0)`. -/
theorem tail2 : ∀ m, (⟨1, 0, 0, m + 1, 0⟩ : Q) [fm]⊢* ⟨0, 1, 2, m, 0⟩ := by
  intro m; step fm; step fm; step fm; finish

/-- Odometer macro for `c ≡ 1 (mod 3)`: `c = 3m+1 ↦ c+1 = 3m+2`. -/
theorem macroM1 : ∀ m, (⟨0, 0, 3 * m + 1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * m + 2, 0, 0⟩ := by
  intro m
  step fm
  have hA : (⟨2, 0, 3 * m, 0, 1⟩ : Q) [fm]⊢* ⟨6 * m + 2, 0, 0, 0, 3 * m + 1⟩ := by
    have h := r4chain (3 * m) 2 1
    rwa [show 2 + 2 * (3 * m) = 6 * m + 2 from by ring,
         show 1 + 3 * m = 3 * m + 1 from by ring] at h
  have hB : (⟨6 * m + 2, 0, 0, 0, 3 * m + 1⟩ : Q) [fm]⊢* ⟨6 * m + 2, 0, 0, 3 * m + 1, 0⟩ := by
    have h := r5chain (3 * m + 1) (6 * m + 2) 0
    rwa [show 0 + (3 * m + 1) = 3 * m + 1 from by ring] at h
  have hC : (⟨6 * m + 2, 0, 0, 3 * m + 1, 0⟩ : Q) [fm]⊢* ⟨2, 0, 0, m + 1, 0⟩ := by
    have h := blockChain (2 * m) 2 (m + 1)
    rwa [show 2 + 3 * (2 * m) = 6 * m + 2 from by ring,
         show (m + 1) + 2 * m = 3 * m + 1 from by ring] at h
  have hT : (⟨2, 0, 0, m + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, m, 0⟩ := tail1 m
  have hD : (⟨0, 0, 2, m, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 * m + 2, 0, 0⟩ :=
    drainN (3 * m) (3 * m + 2) 0 2 m (by omega) (by omega) (by omega)
  exact stepStar_trans hA (stepStar_trans hB (stepStar_trans hC (stepStar_trans hT hD)))

/-- Odometer macro for `c ≡ 2 (mod 3)`: `c = 3m+2 ↦ c+2 = 3m+4`. -/
theorem macroM2 : ∀ m, (⟨0, 0, 3 * m + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * m + 4, 0, 0⟩ := by
  intro m
  step fm
  have hA : (⟨2, 0, 3 * m + 1, 0, 1⟩ : Q) [fm]⊢* ⟨6 * m + 4, 0, 0, 0, 3 * m + 2⟩ := by
    have h := r4chain (3 * m + 1) 2 1
    rwa [show 2 + 2 * (3 * m + 1) = 6 * m + 4 from by ring,
         show 1 + (3 * m + 1) = 3 * m + 2 from by ring] at h
  have hB : (⟨6 * m + 4, 0, 0, 0, 3 * m + 2⟩ : Q) [fm]⊢* ⟨6 * m + 4, 0, 0, 3 * m + 2, 0⟩ := by
    have h := r5chain (3 * m + 2) (6 * m + 4) 0
    rwa [show 0 + (3 * m + 2) = 3 * m + 2 from by ring] at h
  have hC : (⟨6 * m + 4, 0, 0, 3 * m + 2, 0⟩ : Q) [fm]⊢* ⟨1, 0, 0, m + 1, 0⟩ := by
    have h := blockChain (2 * m + 1) 1 (m + 1)
    rwa [show 1 + 3 * (2 * m + 1) = 6 * m + 4 from by ring,
         show (m + 1) + (2 * m + 1) = 3 * m + 2 from by ring] at h
  have hT : (⟨1, 0, 0, m + 1, 0⟩ : Q) [fm]⊢* ⟨0, 1, 2, m, 0⟩ := tail2 m
  have hD : (⟨0, 1, 2, m, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 * m + 4, 0, 0⟩ :=
    drainN (3 * m + 1) (3 * m + 4) 1 2 m (by omega) (by omega) (by omega)
  exact stepStar_trans hA (stepStar_trans hB (stepStar_trans hC (stepStar_trans hT hD)))

/-- Full canonical step: `C(m) ⊢⁺ C(m+1)`. -/
theorem macroC : ∀ m, (⟨0, 0, 3 * m + 1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * (m + 1) + 1, 0, 0⟩ := by
  intro m
  rw [show 3 * (m + 1) + 1 = 3 * m + 4 from by ring]
  exact stepPlus_trans (macroM1 m) (macroM2 m)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 1, 0, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (fun m => (⟨0, 0, 3 * m + 1, 0, 0⟩ : Q)) 0
  intro m
  exact ⟨m + 1, macroC m⟩

end Sz23_694_unofficial_119
