import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #118: [1/6, 9/35, 25/3, 22/5, 14/11, 5/2]

Vector representation:
```
-1 -1  0  0  0
 0  2 -1 -1  0
 0 -1  2  0  0
 1  0 -1  0  1
 1  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt.

The canonical states have the form `(0,0,c,0,0)`. Starting from `c₀` the machine
reaches `(0,0,1,0,0)`. From `(0,0,c,0,0)` the orbit runs an R4-chain to `(c,0,0,0,c)`,
an R5-chain to `(2c,0,0,c,0)`, a `[R6,R2,R1,R1]` block-drain that removes three from the
first register and one from the fourth per round, and finally a coupled `b`/`c`/`d` drain
governed by the conserved quantity `2b+c+3d`. The net effect is the clean odometer
`c → c+1` when `c ≡ 1 (mod 3)` and `c → c+2` when `c ≡ 2 (mod 3)`, so `c` walks through
every natural number not divisible by three and grows without bound: the program never halts.

Author: Claude (Opus 4.8)
Tokens used: 130193
-/

namespace Sz23_694_unofficial_118

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- R4-chain: move `c` into `a` and `e`. -/
theorem r4chain : ∀ n a e, (a, 0, n, 0, e) [fm]⊢* (a + n, 0, 0, 0, e + n) := by
  intro n; induction' n with n ih <;> intro a e
  · exists 0
  · step fm
    apply stepStar_trans (ih (a + 1) (e + 1))
    ring_nf; finish

/-- R5-chain: move `e` into `a` and `d`. -/
theorem r5chain : ∀ n a d, (a, 0, 0, d, n) [fm]⊢* (a + n, 0, 0, d + n, 0) := by
  intro n; induction' n with n ih <;> intro a d
  · exists 0
  · step fm
    apply stepStar_trans (ih (a + 1) (d + 1))
    ring_nf; finish

/-- Load phase: `(0,0,c,0,0) ⊢* (2c,0,0,c,0)`. -/
theorem load : ∀ c, (0, 0, c, 0, 0) [fm]⊢* (2 * c, 0, 0, c, 0) := by
  intro c
  have h1 := r4chain c 0 0
  have h2 := r5chain c c 0
  simp only [Nat.zero_add] at h1 h2
  rw [show c + c = 2 * c from by ring] at h2
  exact stepStar_trans h1 h2

/-- Block-drain: each `[R6,R2,R1,R1]` round removes `3` from `a` and `1` from `d`. -/
theorem blockN : ∀ n A D, (A + 3 * n, 0, 0, D + n, 0) [fm]⊢* (A, 0, 0, D, 0) := by
  intro n; induction' n with n ih <;> intro A D
  · exists 0
  · rw [show A + 3 * (n + 1) = (A + 3 * n + 2) + 1 from by ring,
        show D + (n + 1) = (D + n) + 1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih A D

/-- R3-chain: drain `b` into `c` when `d = 0`. -/
theorem r3chain : ∀ b c, (0, b, c, 0, 0) [fm]⊢* (0, 0, 2 * b + c, 0, 0) := by
  intro b; induction' b with b ih <;> intro c
  · rw [show 2 * 0 + c = c from by ring]; finish
  · step fm
    apply stepStar_trans (ih (c + 2))
    ring_nf; finish

/-- Coupled `b`/`c`/`d` drain preserving `2b+c+3d`. -/
theorem drain : ∀ d b c, (1 ≤ b ∨ 1 ≤ c ∨ d = 0) →
    (0, b, c, d, 0) [fm]⊢* (0, 0, 2 * b + c + 3 * d, 0, 0) := by
  intro d
  induction' d using Nat.strongRecOn with d ih
  intro b c hcond
  rcases d with _ | D
  · rw [show 2 * b + c + 3 * 0 = 2 * b + c from by ring]
    exact r3chain b c
  · rcases c with _ | c'
    · rcases b with _ | b'
      · exfalso; omega
      · step fm; step fm
        apply stepStar_trans (ih D (by omega) (b' + 2) 1 (by omega))
        rw [show 2 * (b' + 2) + 1 + 3 * D = 2 * (b' + 1) + 0 + 3 * (D + 1) from by ring]
        finish
    · step fm
      apply stepStar_trans (ih D (by omega) (b + 2) c' (by omega))
      rw [show 2 * (b + 2) + c' + 3 * D = 2 * b + (c' + 1) + 3 * (D + 1) from by ring]
      finish

/-- Odometer step for `c ≡ 1 (mod 3)`: `(0,0,3k+1,0,0) ⊢⁺ (0,0,3k+2,0,0)`. -/
theorem macroA : ∀ k, (0, 0, 3 * k + 1, 0, 0) [fm]⊢⁺ (0, 0, 3 * k + 2, 0, 0) := by
  intro k
  apply stepStar_stepPlus_stepPlus (load (3 * k + 1))
  rw [show 2 * (3 * k + 1) = 2 + 3 * (2 * k) from by ring,
      show 3 * k + 1 = (k + 1) + 2 * k from by ring]
  apply stepStar_stepPlus_stepPlus (blockN (2 * k) 2 (k + 1))
  step fm; step fm; step fm; step fm
  apply stepStar_trans (drain k 0 2 (by omega))
  ring_nf; finish

/-- Odometer step for `c ≡ 2 (mod 3)`: `(0,0,3k+2,0,0) ⊢⁺ (0,0,3k+4,0,0)`. -/
theorem macroB : ∀ k, (0, 0, 3 * k + 2, 0, 0) [fm]⊢⁺ (0, 0, 3 * k + 4, 0, 0) := by
  intro k
  apply stepStar_stepPlus_stepPlus (load (3 * k + 2))
  rw [show 2 * (3 * k + 2) = 1 + 3 * (2 * k + 1) from by ring,
      show 3 * k + 2 = (k + 1) + (2 * k + 1) from by ring]
  apply stepStar_stepPlus_stepPlus (blockN (2 * k + 1) 1 (k + 1))
  step fm
  apply stepStar_trans (drain (k + 1) 0 1 (by omega))
  ring_nf; finish

/-- Combined canonical macro: `(0,0,3k+1,0,0) ⊢⁺ (0,0,3(k+1)+1,0,0)`. -/
theorem main_trans : ∀ k, (0, 0, 3 * k + 1, 0, 0) [fm]⊢⁺ (0, 0, 3 * (k + 1) + 1, 0, 0) := by
  intro k
  apply stepPlus_trans (macroA k)
  rw [show 3 * (k + 1) + 1 = 3 * k + 4 from by ring]
  exact macroB k

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0 : ℕ), (0 : ℕ), (1 : ℕ), (0 : ℕ), (0 : ℕ)))
  · execute fm 1
  · exact progress_nonhalt_simple
      (fun k ↦ ((0 : ℕ), (0 : ℕ), 3 * k + 1, (0 : ℕ), (0 : ℕ))) 0
      (fun k ↦ ⟨k + 1, main_trans k⟩)

end Sz23_694_unofficial_118
