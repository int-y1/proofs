import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #80: [1/6, 175/2, 4/33, 3/7, 121/5, 7/11]

Vector representation:
```
-1 -1  0  0  0
-1  0  2  1  0
 2 -1  0  0 -1
 0  1  0 -1  0
 0  0 -1  0  2
 0  0  0  1 -1
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 148071
-/

namespace Sz23_694_unofficial_80

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d+1, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Build phase: with `b = 1`, each round moves one unit of `e` into `c` (×4) and `d`. -/
theorem buildB : ∀ m c d, (⟨0,1,c,d,m⟩:Q) [fm]⊢* ⟨0,1,c+4*m,d+m,0⟩ := by
  intro m; induction' m with m ih <;> intro c d
  · finish
  · step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+4) (d+1))
    ring_nf; finish

/-- With `e = 0`, `d` drains into `b`. -/
theorem buildC : ∀ d b c, (⟨0,b,c,d,0⟩:Q) [fm]⊢* ⟨0,b+d,c,0,0⟩ := by
  intro d; induction' d with d ih <;> intro b c
  · finish
  · step fm
    apply stepStar_trans (ih (b+1) c)
    ring_nf; finish

/-- Drain unit: reduces `b` by 6 and `c` by 1. -/
theorem drainUnit : ∀ b c, (⟨0,b+6,c+1,0,0⟩:Q) [fm]⊢* ⟨0,b,c,0,0⟩ := by
  intro b c
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Bulk drain: reduces `b` by `6*k` and `c` by `k`. -/
theorem drainD : ∀ k b c, (⟨0,b+6*k,c+k,0,0⟩:Q) [fm]⊢* ⟨0,b,c,0,0⟩ := by
  intro k; induction' k with k ih <;> intro b c
  · finish
  · apply stepStar_trans (drainUnit (b+6*k) (c+k))
    exact ih b c

/-- Drain `c` into `e` (each unit `c` gives `+2` to `e`). -/
theorem cdrain : ∀ c e, (⟨0,0,c,0,e⟩:Q) [fm]⊢* ⟨0,0,0,0,e+2*c⟩ := by
  intro c; induction' c with c ih <;> intro e
  · finish
  · step fm
    apply stepStar_trans (ih (e+2))
    ring_nf; finish

/-- Residue-3 tail: from `(0,3,c+1,0,0)` reach the fully drained state. -/
theorem tail3 : ∀ c, (⟨0,3,c+1,0,0⟩:Q) [fm]⊢* ⟨0,0,0,0,2*c+1⟩ := by
  intro c
  step fm; step fm; step fm; step fm
  apply stepStar_trans (cdrain c 1)
  ring_nf; finish

/-- Residue-5 opening: consumes the extra `b` and re-enters a build. -/
theorem open5 : ∀ c, (⟨0,5,c+1,0,0⟩:Q) [fm]⊢* ⟨0,1,c+2,0,0⟩ := by
  intro c
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Rebuild transform: from `(0,1,c+1,0,0)` add 7 to `c` and go to `b = 3`. -/
theorem plus7 : ∀ c, (⟨0,1,c+1,0,0⟩:Q) [fm]⊢* ⟨0,3,c+8,0,0⟩ := by
  intro c
  step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro transition for a drained state with `e ≡ 3 (mod 6)`. -/
theorem macro3 (t : ℕ) : (⟨0,0,0,0,6*t+3⟩:Q) [fm]⊢⁺ ⟨0,0,0,0,46*t+15⟩ := by
  step fm; step fm
  apply stepStar_trans (buildB (6*t+2) 0 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (buildC (6*t+2) 1 (4*(6*t+2)))
  rw [show (1+(6*t+2)) = 3+6*t from by ring, show (4*(6*t+2)) = (23*t+8)+t from by ring]
  apply stepStar_trans (drainD t 3 (23*t+8))
  apply stepStar_trans (tail3 (23*t+7))
  ring_nf; finish

/-- Macro transition for a drained state with `e ≡ 5 (mod 6)`. -/
theorem macro5 (t : ℕ) : (⟨0,0,0,0,6*t+5⟩:Q) [fm]⊢⁺ ⟨0,0,0,0,46*t+47⟩ := by
  step fm; step fm
  apply stepStar_trans (buildB (6*t+4) 0 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (buildC (6*t+4) 1 (4*(6*t+4)))
  rw [show (1+(6*t+4)) = 5+6*t from by ring, show (4*(6*t+4)) = (23*t+16)+t from by ring]
  apply stepStar_trans (drainD t 5 (23*t+16))
  apply stepStar_trans (open5 (23*t+15))
  apply stepStar_trans (plus7 (23*t+16))
  apply stepStar_trans (tail3 (23*t+23))
  ring_nf; finish

/-- Macro transition for a drained state with `e ≡ 1 (mod 6)` (and `e ≥ 7`). -/
theorem macro1 (t : ℕ) : (⟨0,0,0,0,6*t+7⟩:Q) [fm]⊢⁺ ⟨0,0,0,0,46*t+59⟩ := by
  step fm; step fm
  apply stepStar_trans (buildB (6*t+6) 0 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (buildC (6*t+6) 1 (4*(6*t+6)))
  rw [show (1+(6*t+6)) = 1+6*(t+1) from by ring, show (4*(6*t+6)) = (23*t+23)+(t+1) from by ring]
  apply stepStar_trans (drainD (t+1) 1 (23*t+23))
  apply stepStar_trans (plus7 (23*t+22))
  apply stepStar_trans (tail3 (23*t+29))
  ring_nf; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,0,0,0,17⟩) (by execute fm 25)
  refine progress_nonhalt (fun q => ∃ j, q = (⟨0,0,0,0,2*j+3⟩:Q)) ?_ ⟨7, rfl⟩
  rintro c ⟨j, rfl⟩
  have h3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases h3 with h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, j = 3*t := ⟨j/3, by omega⟩
    refine ⟨⟨0,0,0,0,2*(23*t+6)+3⟩, ⟨23*t+6, rfl⟩, ?_⟩
    rw [show 2*(3*t)+3 = 6*t+3 from by ring, show 2*(23*t+6)+3 = 46*t+15 from by ring]
    exact macro3 t
  · obtain ⟨t, rfl⟩ : ∃ t, j = 3*t+1 := ⟨j/3, by omega⟩
    refine ⟨⟨0,0,0,0,2*(23*t+22)+3⟩, ⟨23*t+22, rfl⟩, ?_⟩
    rw [show 2*(3*t+1)+3 = 6*t+5 from by ring, show 2*(23*t+22)+3 = 46*t+47 from by ring]
    exact macro5 t
  · obtain ⟨t, rfl⟩ : ∃ t, j = 3*t+2 := ⟨j/3, by omega⟩
    refine ⟨⟨0,0,0,0,2*(23*t+28)+3⟩, ⟨23*t+28, rfl⟩, ?_⟩
    rw [show 2*(3*t+2)+3 = 6*t+7 from by ring, show 2*(23*t+28)+3 = 46*t+59 from by ring]
    exact macro1 t

end Sz23_694_unofficial_80
