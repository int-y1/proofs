import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #59: [1/30, 3/77, 14/3, 6655/2, 343/5]

Vector representation:
```
-1 -1 -1  0  0
 0  1  0 -1 -1
 1 -1  0  1  0
-1  0  1  0  3
 0  0 -1  3  0
```

This Fractran program doesn't halt.

The orbit funnels through "block-start" canonical states `⟨0,0,C,0,3C+2⟩` with `C` odd.
From such a state the machine drains `C` in steps of `4` (each `⟨0,0,c,0,e⟩ ⊢ ⟨0,0,c-4,0,e-6⟩`)
until `c` reaches `1` or `3`, then performs a refill that rebuilds a larger `C`. The resulting
index map `C ↦ (3C+3)/2` (when `C ≡ 1 mod 4`) or `C ↦ (3C+1)/2` (when `C ≡ 3 mod 4`) is
Collatz-like but strictly increasing, so the machine runs forever. Widening the canonical
family with the `C mod 2` carry (`C = 2k+1`) turns the two residue cases into two clean
affine macro-transitions, proven below as `typeA` and `typeB`.

Author: Claude
Tokens used: 249446
-/

namespace Sz23_694_unofficial_59

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+3⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | _ => none

/-- Reshape endpoints of a `⊢*` fact. -/
theorem cast_ss {A A' B B' : Q} (hA : A = A') (hB : B = B') (h : A' [fm]⊢* B') : A [fm]⊢* B := by
  rw [hA, hB]; exact h

/-- Reshape endpoints of a `⊢⁺` fact. -/
theorem cast_sp {A A' B B' : Q} (hA : A = A') (hB : B = B') (h : A' [fm]⊢⁺ B') : A [fm]⊢⁺ B := by
  rw [hA, hB]; exact h

/-! ## Building-block phases -/

/-- One drain: `⟨0,0,c+5,0,e+6⟩ ⊢ ⟨0,0,c+1,0,e⟩` (13 steps). -/
theorem drain_one (c e : ℕ) : (⟨0,0,c+5,0,e+6⟩ : Q) [fm]⊢* ⟨0,0,c+1,0,e⟩ := by
  execute fm 13

/-- Chain of `j` drains. -/
theorem drain_chain : ∀ j c e, (⟨0,0,c+1+4*j,0,e+6*j⟩ : Q) [fm]⊢* ⟨0,0,c+1,0,e⟩ := by
  intro j; induction' j with j ih <;> intro c e
  · finish
  · rw [show c+1+4*(j+1) = c+4*j+5 from by ring, show e+6*(j+1) = e+6*j+6 from by ring]
    apply stepStar_trans (drain_one (c+4*j) (e+6*j))
    rw [show c+4*j+1 = c+1+4*j from by ring]
    exact ih c e

/-- The `d = 3` pump core: `⟨a,2,0,1,n⟩ ⊢* ⟨a+n,2,0,1,0⟩`. -/
theorem core_d3 : ∀ n a, (⟨a,2,0,1,n⟩ : Q) [fm]⊢* ⟨a+n,2,0,1,0⟩ := by
  intro n; induction' n with n ih <;> intro a
  · finish
  · step fm; step fm
    apply stepStar_trans (ih (a+1))
    ring_nf; finish

/-- The `d = 1` pump core: `⟨a,0,0,1,n⟩ ⊢* ⟨a+n,0,0,1,0⟩`. -/
theorem core_d1 : ∀ n a, (⟨a,0,0,1,n⟩ : Q) [fm]⊢* ⟨a+n,0,0,1,0⟩ := by
  intro n; induction' n with n ih <;> intro a
  · finish
  · step fm; step fm
    apply stepStar_trans (ih (a+1))
    ring_nf; finish

/-- Pump `e` into `a` with `d = 3`. -/
theorem pump_d3 (e : ℕ) : (⟨0,0,0,3,e+3⟩ : Q) [fm]⊢* ⟨e+3,0,0,3,0⟩ := by
  step fm; step fm; step fm; step fm
  apply stepStar_trans (core_d3 e 1)
  rw [show (1+e : ℕ) = e+1 from by ring]
  step fm; step fm
  ring_nf; finish

/-- Pump `e` into `a` with `d = 1`. -/
theorem pump_d1 (f : ℕ) : (⟨0,0,0,1,f+1⟩ : Q) [fm]⊢* ⟨f+1,0,0,1,0⟩ := by
  step fm; step fm
  apply stepStar_trans (core_d1 f 1)
  ring_nf; finish

/-- Reduce `d` from `3` to `2` (7 steps). -/
theorem rd32 (a : ℕ) : (⟨a+2,0,0,3,0⟩ : Q) [fm]⊢* ⟨a+2,0,0,2,0⟩ := by
  execute fm 7

/-- Reduce `d` from `2` to `1` (7 steps). -/
theorem rd21 (a : ℕ) : (⟨a+2,0,0,2,0⟩ : Q) [fm]⊢* ⟨a+2,0,0,1,0⟩ := by
  execute fm 7

/-- Finish the `d`-conversion: `⟨a+2,0,0,1,0⟩ ⊢* ⟨a,0,0,0,2⟩` (3 steps). -/
theorem finishD (a : ℕ) : (⟨a+2,0,0,1,0⟩ : Q) [fm]⊢* ⟨a,0,0,0,2⟩ := by
  execute fm 3

/-- Convert `⟨a+2,0,0,3,0⟩` down to `⟨a,0,0,0,2⟩`. -/
theorem conv_d3 (a : ℕ) : (⟨a+2,0,0,3,0⟩ : Q) [fm]⊢* ⟨a,0,0,0,2⟩ := by
  apply stepStar_trans (rd32 a)
  apply stepStar_trans (rd21 a)
  exact finishD a

/-- The `c = 3` refill opener: `⟨0,0,3,0,e+4⟩ ⊢* ⟨0,0,0,1,e⟩` (9 steps). -/
theorem q1 (e : ℕ) : (⟨0,0,3,0,e+4⟩ : Q) [fm]⊢* ⟨0,0,0,1,e⟩ := by
  execute fm 9

/-- Rebuild `c` from `a` via the `R4` chain: `⟨m,0,c,0,e⟩ ⊢* ⟨0,0,c+m,0,e+3*m⟩`. -/
theorem p4 : ∀ m c e, (⟨m,0,c,0,e⟩ : Q) [fm]⊢* ⟨0,0,c+m,0,e+3*m⟩ := by
  intro m; induction' m with m ih <;> intro c e
  · finish
  · step fm
    apply stepStar_trans (ih (c+1) (e+3))
    ring_nf; finish

/-! ## Macro transitions on the canonical family -/

/-- `C ≡ 1 mod 4` block macro. -/
theorem typeA (j : ℕ) :
    (⟨0,0,4*j+1,0,12*j+5⟩ : Q) [fm]⊢⁺ ⟨0,0,6*j+3,0,18*j+11⟩ := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq, true_and] at h; omega)
  apply stepStar_trans
    (cast_ss (by simp only [Prod.mk.injEq, true_and]; omega) rfl (drain_chain j 0 (6*j+5)))
  apply stepStar_trans
    (show (⟨0,0,1,0,6*j+5⟩ : Q) [fm]⊢* ⟨0,0,0,3,6*j+5⟩ from step_stepStar (by rfl))
  apply stepStar_trans (pump_d3 (6*j+2))
  apply stepStar_trans (conv_d3 (6*j+3))
  exact cast_ss rfl (by simp only [Prod.mk.injEq, true_and]; omega) (p4 (6*j+3) 0 2)

/-- `C ≡ 3 mod 4` block macro. -/
theorem typeB (j : ℕ) :
    (⟨0,0,4*j+3,0,12*j+11⟩ : Q) [fm]⊢⁺ ⟨0,0,6*j+5,0,18*j+17⟩ := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq, true_and] at h; omega)
  apply stepStar_trans
    (cast_ss (by simp only [Prod.mk.injEq, true_and]; omega) rfl (drain_chain j 2 (6*j+11)))
  apply stepStar_trans (q1 (6*j+7))
  apply stepStar_trans (pump_d1 (6*j+6))
  apply stepStar_trans (finishD (6*j+5))
  exact cast_ss rfl (by simp only [Prod.mk.injEq, true_and]; omega) (p4 (6*j+5) 0 2)

/-- Every canonical block-start advances to a larger canonical block-start. -/
theorem advance (k : ℕ) :
    ∃ k', (⟨0,0,2*k+1,0,6*k+5⟩ : Q) [fm]⊢⁺ ⟨0,0,2*k'+1,0,6*k'+5⟩ := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨3*j+1, cast_sp (by simp only [Prod.mk.injEq, true_and]; omega)
      (by simp only [Prod.mk.injEq, true_and]; omega) (typeA j)⟩
  · exact ⟨3*j+2, cast_sp (by simp only [Prod.mk.injEq, true_and]; omega)
      (by simp only [Prod.mk.injEq, true_and]; omega) (typeB j)⟩

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,0,1,0,5⟩) (by execute fm 26)
  apply progress_nonhalt (fun q ↦ ∃ k, q = (⟨0,0,2*k+1,0,6*k+5⟩ : Q))
  · rintro q ⟨k, rfl⟩
    obtain ⟨k', htr⟩ := advance k
    exact ⟨⟨0,0,2*k'+1,0,6*k'+5⟩, ⟨k', rfl⟩, htr⟩
  · exact ⟨0, rfl⟩
