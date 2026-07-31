import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #447: [63/10, 363/2, 4/77, 5/3, 21/11]

Vector representation:
```
-1  2 -1  1  0
-1  1  0  0  2
 2  0  0 -1 -1
 0 -1  1  0  0
 0  1  0  1 -1
```

This Fractran program doesn't halt.

The orbit funnels into the canonical family `(0, 0, C, 0, F+2)` with a clean
two-parameter affine macro `(C, F) ↦ (3C+3, C+F+2)`, starting from `(C, F) = (1, 0)`.
One macro-step opens the round (`R5, R3`), drains register `c` two-at-a-time via
`R1,R1,R3` blocks (with an `R1,R2,R3` tail when `C` is odd), then drains the
accumulated `d` via `R2,R2,R3` blocks, and finally pours the accumulator `b` back
into `c` via `R4`. Registers `C` and `F` grow without bound (`C` roughly triples
each round while `F` gains `C`), and the only positivity needed to keep the round
firing is `C ≤ 2F+1`, which is preserved by the macro (`2(C+F+2)+1 ≥ 3C+3`) and
holds at the start (`1 ≤ 1`). Hence every canonical state reaches the next one and
the machine never halts.

Author: Claude
Tokens used: 110661
-/

namespace Sz23_694_unofficial_447

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- Opening of a round (`R5`, `R3`): `(0,0,C,0,F+2) ⊢⁺ (2,1,C,0,F)`. -/
theorem phase0 : ∀ C F, (⟨0,0,C,0,F+2⟩ : Q) [fm]⊢⁺ ⟨2,1,C,0,F⟩ := by
  intro C F; step fm; step fm; finish

/-- `c`-drain block (`R1,R1,R3` repeated): removes `2k` from `c`, building `d`. -/
theorem cDrainGen : ∀ k B c0 d e,
    (⟨2,B,c0+2*k,d,e+k⟩ : Q) [fm]⊢* ⟨2,B+4*k,c0,d+k,e⟩ := by
  intro k; induction' k with k ih <;> intro B c0 d e
  · exists 0
  · rw [show c0+2*(k+1) = (c0+2*k+1)+1 from by ring,
        show e+(k+1) = (e+k)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (B+4) c0 (d+1) e); ring_nf; finish

/-- Odd `c`-tail (`R1,R2,R3`): removes the last unit of `c`. -/
theorem oddTail : ∀ B d e, (⟨2,B,1,d,e⟩ : Q) [fm]⊢* ⟨2,B+3,0,d,e+1⟩ := by
  intro B d e; step fm; step fm; step fm; finish

/-- `d`-drain block (`R2,R2,R3` repeated): drains `d`, growing `e`. -/
theorem dDrain : ∀ d B e, (⟨2,B,0,d,e⟩ : Q) [fm]⊢* ⟨2,B+2*d,0,0,e+3*d⟩ := by
  intro d; induction' d with d ih <;> intro B e
  · exists 0
  · step fm; step fm; step fm
    apply stepStar_trans (ih (B+2) (e+3)); ring_nf; finish

/-- Round tail (`R2,R2`): empties `a`. -/
theorem r2r2tail : ∀ B e, (⟨2,B,0,0,e⟩ : Q) [fm]⊢* ⟨0,B+2,0,0,e+4⟩ := by
  intro B e; step fm; step fm; finish

/-- `b`-drain (`R4` repeated): pours the accumulator `b` into `c`. -/
theorem bDrain : ∀ B c e, (⟨0,B,c,0,e⟩ : Q) [fm]⊢* ⟨0,0,c+B,0,e⟩ := by
  intro B; induction' B with B ih <;> intro c e
  · exists 0
  · step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+B = c+(B+1) from by ring]; finish

/-- The canonical macro-step `(C, F) ↦ (3C+3, C+F+2)`. -/
theorem cycle : ∀ C F, C ≤ 2*F+1 →
    (⟨0,0,C,0,F+2⟩ : Q) [fm]⊢⁺ ⟨0,0,3*C+3,0,C+F+2+2⟩ := by
  intro C F h
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' C
  · -- even `C = 2k`
    obtain ⟨s, rfl⟩ : ∃ s, F = k + s := ⟨F - k, by omega⟩
    have h0 := phase0 (2*k) (k+s)
    have h1 : (⟨2,1,2*k,0,k+s⟩ : Q) [fm]⊢* ⟨2,4*k+1,0,k,s⟩ := by
      have h := cDrainGen k 1 0 0 s
      rwa [show (0:ℕ)+2*k = 2*k from by ring, show s+k = k+s from by ring,
           show (1:ℕ)+4*k = 4*k+1 from by ring, show (0:ℕ)+k = k from by ring] at h
    have h2 : (⟨2,4*k+1,0,k,s⟩ : Q) [fm]⊢* ⟨2,6*k+1,0,0,s+3*k⟩ := by
      have h := dDrain k (4*k+1) s
      rwa [show (4*k+1)+2*k = 6*k+1 from by ring] at h
    have h3 := r2r2tail (6*k+1) (s+3*k)
    have h4 := bDrain (6*k+3) 0 (s+3*k+4)
    have chain := stepPlus_stepStar_stepPlus h0
      (stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4)))
    rwa [show (0:ℕ)+(6*k+3) = 3*(2*k)+3 from by ring,
         show s+3*k+4 = 2*k+(k+s)+2+2 from by ring] at chain
  · -- odd `C = 2k+1`
    obtain ⟨s, rfl⟩ : ∃ s, F = k + s := ⟨F - k, by omega⟩
    have h0 := phase0 (2*k+1) (k+s)
    have h1 : (⟨2,1,2*k+1,0,k+s⟩ : Q) [fm]⊢* ⟨2,4*k+1,1,k,s⟩ := by
      have h := cDrainGen k 1 1 0 s
      rwa [show (1:ℕ)+2*k = 2*k+1 from by ring, show s+k = k+s from by ring,
           show (1:ℕ)+4*k = 4*k+1 from by ring, show (0:ℕ)+k = k from by ring] at h
    have ht : (⟨2,4*k+1,1,k,s⟩ : Q) [fm]⊢* ⟨2,4*k+4,0,k,s+1⟩ := by
      have h := oddTail (4*k+1) k s
      rwa [show (4*k+1)+3 = 4*k+4 from by ring] at h
    have h2 : (⟨2,4*k+4,0,k,s+1⟩ : Q) [fm]⊢* ⟨2,6*k+4,0,0,s+3*k+1⟩ := by
      have h := dDrain k (4*k+4) (s+1)
      rwa [show (4*k+4)+2*k = 6*k+4 from by ring,
           show (s+1)+3*k = s+3*k+1 from by ring] at h
    have h3 := r2r2tail (6*k+4) (s+3*k+1)
    have h4 := bDrain (6*k+6) 0 (s+3*k+5)
    have chain := stepPlus_stepStar_stepPlus h0
      (stepStar_trans h1 (stepStar_trans ht
        (stepStar_trans h2 (stepStar_trans h3 h4))))
    rwa [show (0:ℕ)+(6*k+6) = 3*(2*k+1)+3 from by ring,
         show s+3*k+5 = 2*k+1+(k+s)+2+2 from by ring] at chain

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,0,1,0,2⟩) (by execute fm 2)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C F, q = (⟨0,0,C,0,F+2⟩ : Q) ∧ C ≤ 2*F+1)
  · rintro c ⟨C, F, rfl, hCF⟩
    exact ⟨⟨0,0,3*C+3,0,C+F+2+2⟩, ⟨3*C+3, C+F+2, rfl, by omega⟩, cycle C F hCF⟩
  · exact ⟨1, 0, rfl, by omega⟩

end Sz23_694_unofficial_447
