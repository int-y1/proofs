import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #451: [63/10, 4/77, 363/2, 5/3, 21/11]

Vector representation:
```
-1  2 -1  1  0
 2  0  0 -1 -1
-1  1  0  0  2
 0 -1  1  0  0
 0  1  0  1 -1
```

This Fractran program doesn't halt.

The orbit funnels into the canonical family `(0, 0, C, 0, F+2)` with the clean
two-parameter affine macro `(C, F) ↦ (3C+3, C+F+2)`, starting from `(C, F) = (1, 0)`.
This is the same canonical family and macro as the priority-swapped machine #447, but
the internal phases differ because the `(d,e)`-rule now outranks the `a`-rule. One
macro-step opens the round (`R5`, then the `(d,e)`-rule), drains register `c`
two-at-a-time via `R1,R1,(d,e)` blocks (feeding an accumulator into `d`), then drains
the interleaved `(a,d,e)` bookkeeping — where `a` oscillates but `a+e` strictly
increases, so the round never stalls — until `a` and `d` are empty, and finally pours
the accumulator `b` back into `c`. Registers `C` and `F` grow without bound (`C` roughly
triples each round while `F` gains `C`), and the only positivity needed is `C ≤ 2F+1`,
which is preserved by the macro (`2(C+F+2)+1 ≥ 3C+3`) and holds at the start (`1 ≤ 1`).
Hence every canonical state reaches the next one and the machine never halts.

Author: Claude
Tokens used: 115432
-/

namespace Sz23_694_unofficial_451

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+2⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- The `(d,e)`-rule with `c = 0` fixed (generic over the symbolic register `a`). -/
theorem sRde0 : ∀ a B d e, (⟨a, B, 0, d+1, e+1⟩ : Q) [fm]⊢ ⟨a+2, B, 0, d, e⟩ := by
  intro a B d e; rcases a with _ | a <;> rfl

/-- The `a`-rule with `d = 0` fixed. -/
theorem sRa_d0 : ∀ a B e, (⟨a+1, B, 0, 0, e⟩ : Q) [fm]⊢ ⟨a, B+1, 0, 0, e+2⟩ := by
  intro a B e; rcases e with _ | e <;> rfl

/-- The `a`-rule with `e = 0` fixed. -/
theorem sRa_e0 : ∀ a B d, (⟨a+1, B, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, B+1, 0, d, 2⟩ := by
  intro a B d; rcases d with _ | d <;> rfl

/-- `c`-drain block (`R1,R1,(d,e)` repeated): removes `2k` from `c`, building `d`. -/
theorem cDrainBlocks : ∀ k B c d e,
    (⟨2, B, c + 2 * k, d, e + k⟩ : Q) [fm]⊢* ⟨2, B + 4 * k, c, d + k, e⟩ := by
  intro k; induction' k with k ih <;> intro B c d e
  · exists 0
  · rw [show c + 2 * (k + 1) = (c + 2 * k + 1) + 1 from by ring,
        show e + (k + 1) = (e + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (B + 4) c (d + 1) e); ring_nf; finish

/-- The interleaved `(a,d)`-drain. From `(a, B, 0, d, e)` the round drains both `a` and
`d`, ending at `(0, B+a+2d, 0, 0, e+2a+3d)`; the invariant `a + e ≥ 1` (which strictly
grows) guarantees the `(d,e)`-rule always has fuel, so the round never stalls. -/
theorem phase3 : ∀ (N a d e B : ℕ), a + 3 * d = N → (1 ≤ a ∨ 1 ≤ e) →
    (⟨a, B, 0, d, e⟩ : Q) [fm]⊢* ⟨0, B + a + 2 * d, 0, 0, e + 2 * a + 3 * d⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a d e B hN hcond
  rcases d with _ | d
  · rcases a with _ | a
    · ring_nf; finish
    · apply stepStar_trans (step_stepStar (sRa_d0 a B e))
      apply stepStar_trans (ih a (by omega) a 0 (e + 2) (B + 1) (by omega) (Or.inr (by omega)))
      ring_nf; finish
  · rcases e with _ | e
    · rcases a with _ | a
      · exfalso; omega
      · apply stepStar_trans (step_stepStar (sRa_e0 a B (d + 1)))
        apply stepStar_trans
          (ih (a + 3 * (d + 1)) (by omega) a (d + 1) 2 (B + 1) (by omega) (Or.inr (by omega)))
        ring_nf; finish
    · apply stepStar_trans (step_stepStar (sRde0 a B d e))
      apply stepStar_trans
        (ih (a + 2 + 3 * d) (by omega) (a + 2) d e B (by omega) (Or.inl (by omega)))
      ring_nf; finish

/-- `b`-drain (`R4` repeated): pours the accumulator `b` into `c`. -/
theorem bDrain : ∀ B c e, (⟨0, B, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + B, 0, e⟩ := by
  intro B; induction' B with B ih <;> intro c e
  · exists 0
  · step fm
    apply stepStar_trans (ih (c + 1) e)
    rw [show (c + 1) + B = c + (B + 1) from by ring]; finish

/-- The canonical macro-step `(C, F) ↦ (3C+3, C+F+2)`. -/
theorem cycle : ∀ C F, C ≤ 2 * F + 1 →
    (⟨0, 0, C, 0, F+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*C+3, 0, C+F+2+2⟩ := by
  intro C F h
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' C
  · -- even `C = 2k`
    obtain ⟨s, rfl⟩ : ∃ s, F = k + s := ⟨F - k, by omega⟩
    have hopen : (⟨0, 0, 2*k, 0, (k+s)+2⟩ : Q) [fm]⊢⁺ ⟨2, 1, 2*k, 0, k+s⟩ := by
      step fm; step fm; finish
    have hc := cDrainBlocks k 1 0 0 s
    rw [show (0:ℕ) + 2 * k = 2 * k from by ring, show s + k = k + s from by ring,
        show (1:ℕ) + 4 * k = 4 * k + 1 from by ring, show (0:ℕ) + k = k from by ring] at hc
    have hp := phase3 (2 + 3 * k) 2 k s (4*k+1) (by ring) (by omega)
    rw [show (4*k+1) + 2 + 2 * k = 6*k+3 from by ring,
        show s + 2 * 2 + 3 * k = s+3*k+4 from by ring] at hp
    have hb := bDrain (6*k+3) 0 (s+3*k+4)
    rw [show (0:ℕ) + (6*k+3) = 6*k+3 from by ring] at hb
    have chain := stepPlus_stepStar_stepPlus hopen (stepStar_trans hc (stepStar_trans hp hb))
    rwa [show 6*k+3 = 3*(2*k)+3 from by ring,
         show s+3*k+4 = 2*k+(k+s)+2+2 from by ring] at chain
  · -- odd `C = 2k+1`
    obtain ⟨s, rfl⟩ : ∃ s, F = k + s := ⟨F - k, by omega⟩
    have hopen : (⟨0, 0, 2*k+1, 0, (k+s)+2⟩ : Q) [fm]⊢⁺ ⟨2, 1, 2*k+1, 0, k+s⟩ := by
      step fm; step fm; finish
    have hc := cDrainBlocks k 1 1 0 s
    rw [show (1:ℕ) + 2 * k = 2 * k + 1 from by ring, show s + k = k + s from by ring,
        show (1:ℕ) + 4 * k = 4 * k + 1 from by ring, show (0:ℕ) + k = k from by ring] at hc
    have htail : (⟨2, 4*k+1, 1, k, s⟩ : Q) [fm]⊢* ⟨1, 4*k+3, 0, k+1, s⟩ := by
      step fm; finish
    have hp := phase3 (1 + 3 * (k+1)) 1 (k+1) s (4*k+3) (by ring) (by omega)
    rw [show (4*k+3) + 1 + 2 * (k+1) = 6*k+6 from by ring,
        show s + 2 * 1 + 3 * (k+1) = s+3*k+5 from by ring] at hp
    have hb := bDrain (6*k+6) 0 (s+3*k+5)
    rw [show (0:ℕ) + (6*k+6) = 6*k+6 from by ring] at hb
    have chain := stepPlus_stepStar_stepPlus hopen
      (stepStar_trans hc (stepStar_trans htail (stepStar_trans hp hb)))
    rwa [show 6*k+6 = 3*(2*k+1)+3 from by ring,
         show s+3*k+5 = 2*k+1+(k+s)+2+2 from by ring] at chain

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,0,1,0,2⟩) (by execute fm 2)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C F, q = (⟨0,0,C,0,F+2⟩ : Q) ∧ C ≤ 2*F+1)
  · rintro c ⟨C, F, rfl, hCF⟩
    exact ⟨⟨0,0,3*C+3,0,C+F+2+2⟩, ⟨3*C+3, C+F+2, rfl, by omega⟩, cycle C F hCF⟩
  · exact ⟨1, 0, rfl, by omega⟩

end Sz23_694_unofficial_451
