import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Parity

/-!
# sz23_694_unofficial #286: [35/6, 28/605, 1331/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  1  0
 2  0 -1  1 -2
-1  0  0  0  3
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program doesn't halt.

After a 1-step bootstrap the orbit settles onto the canonical family
`C(b,g) = (0, b, 0, 0, b + 2g + 3)` (states with `a = c = d = 0`). Each canonical
state runs a single macro `C(b,g) ⊢⁺ C(2b+1, g+1)`: one `R5`, a super-round phase
(`R2,R1,R1` peeling `b` down by two while shifting `c,d` and draining `e`), an
`R2/R3` interleaved drain of the remaining `c` (with `R3` refilling `e` from `a`
whenever `e` runs low — a coupled drain measured by `a + 3c`), and a final `R4`
transfer draining `d` into `b`. The size register `b` follows the exact odometer
`b ↦ 2b+1` (so `b = 2^n - 1` grows without bound) while `e` grows in step, so the
machine never halts.

Although the machine is a register relabeling (swap `b ↔ e`) of the proven
holdout #264, the priority swap of its two four-register rules makes its
micro-trajectory genuinely different, so the proof is worked out against #286's
own arms.

Author: Claude Code (Opus 4.8)
Tokens used: 127160
-/

namespace Sz23_694_unofficial_286

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+2⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+3⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-! ## Single-step lemmas (guarded so the `fm` match reduces). -/

theorem sA1 (a b c d e : ℕ) : (⟨a+1, b+1, c, d, e⟩ : Q) [fm]⊢ ⟨a, b, c+1, d+1, e⟩ := rfl

theorem sA2a0 (b c d e : ℕ) : (⟨0, b, c+1, d, e+2⟩ : Q) [fm]⊢ ⟨2, b, c, d+1, e⟩ := by
  rcases b with _ | b <;> rfl

theorem sA2b0 (a c d e : ℕ) : (⟨a, 0, c+1, d, e+2⟩ : Q) [fm]⊢ ⟨a+2, 0, c, d+1, e⟩ := by
  rcases a with _ | a <;> rfl

theorem sA3c0 (a d e : ℕ) : (⟨a+1, 0, 0, d, e⟩ : Q) [fm]⊢ ⟨a, 0, 0, d, e+3⟩ := rfl

theorem sA3e0 (a c d : ℕ) : (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 0, c, d, 3⟩ := by
  rcases c with _ | c <;> rfl

theorem sA3e1 (a c d : ℕ) : (⟨a+1, 0, c, d, 1⟩ : Q) [fm]⊢ ⟨a, 0, c, d, 4⟩ := by
  rcases c with _ | c <;> rfl

theorem sA4 (b d e : ℕ) : (⟨0, b, 0, d+1, e⟩ : Q) [fm]⊢ ⟨0, b+1, 0, d, e⟩ := rfl

theorem sA5 (b e : ℕ) : (⟨0, b, 0, 0, e+1⟩ : Q) [fm]⊢ ⟨0, b, 1, 0, e⟩ := rfl

/-! ## Phase lemmas. -/

/-- One super-round `R2,R1,R1`: removes two from `b`, adds one to `c`, three to `d`,
drains two from `e`. -/
theorem sround (b c d e : ℕ) :
    (⟨0, b+2, c+1, d, e+2⟩ : Q) [fm]⊢* ⟨0, b, c+2, d+3, e⟩ := by
  apply stepStar_trans (step_stepStar (sA2a0 (b+2) c d e))
  apply stepStar_trans (step_stepStar (sA1 1 (b+1) c (d+1) e))
  exact step_stepStar (sA1 0 b (c+1) (d+2) e)

/-- `k` super-rounds, reducing `b` by `2k` down to a leftover `B ∈ {0,1}`. -/
theorem srPhase (k : ℕ) : ∀ B c d e,
    (⟨0, B + 2*k, c+1, d, e + 2*k⟩ : Q) [fm]⊢* ⟨0, B, c+1+k, d+3*k, e⟩ := by
  induction k with
  | zero =>
    intro B c d e
    rw [show B + 2*0 = B from by ring, show e + 2*0 = e from by ring,
        show c+1+0 = c+1 from by ring, show d+3*0 = d from by ring]; exists 0
  | succ k ih =>
    intro B c d e
    rw [show B + 2*(k+1) = (B + 2*k) + 2 from by ring,
        show e + 2*(k+1) = (e + 2*k) + 2 from by ring,
        show c+1+(k+1) = (c+1)+1+k from by ring,
        show d+3*(k+1) = (d+3)+3*k from by ring]
    apply stepStar_trans (sround (B + 2*k) c d (e + 2*k))
    exact ih B (c+1) (d+3) e

/-- Coupled drain of `c` (via `R2`) while `R3` refills `e` from `a` whenever `e` runs
low; measured by `a + 3c`.  Ends draining `a` fully into `e`. -/
theorem drain (M : ℕ) : ∀ a C D E, a + 3*C = M → (a ≥ 1 ∨ E ≥ 2 ∨ C = 0) →
    (⟨a, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D + C, E + 3*a + 4*C⟩ := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro a C D E hM hcond
    rcases C with _ | C
    · rcases a with _ | a
      · rw [show D + 0 = D from by ring, show E + 3*0 + 4*0 = E from by ring]; exists 0
      · have hih := ih a (by omega) a 0 D (E+3) (by ring) (Or.inr (Or.inr rfl))
        rw [show D + 0 = D from by ring,
            show E + 3*(a+1) + 4*0 = (E+3) + 3*a + 4*0 from by ring]
        exact stepStar_trans (step_stepStar (sA3c0 a D E)) hih
    · rcases E with _ | _ | E
      · rcases a with _ | a
        · exfalso; rcases hcond with h | h | h <;> omega
        · have hih := ih (a + 3*(C+1)) (by omega) a (C+1) D 3 (by ring)
            (Or.inr (Or.inl (by omega)))
          rw [show (0:ℕ) + 3*(a+1) + 4*(C+1) = 3 + 3*a + 4*(C+1) from by ring]
          exact stepStar_trans (step_stepStar (sA3e0 a (C+1) D)) hih
      · rcases a with _ | a
        · exfalso; rcases hcond with h | h | h <;> omega
        · have hih := ih (a + 3*(C+1)) (by omega) a (C+1) D 4 (by ring)
            (Or.inr (Or.inl (by omega)))
          rw [show (1:ℕ) + 3*(a+1) + 4*(C+1) = 4 + 3*a + 4*(C+1) from by ring]
          exact stepStar_trans (step_stepStar (sA3e1 a (C+1) D)) hih
      · have hih := ih ((a+2) + 3*C) (by omega) (a+2) C (D+1) E (by ring) (Or.inl (by omega))
        rw [show D + (C+1) = (D+1) + C from by ring,
            show (E+2) + 3*a + 4*(C+1) = E + 3*(a+2) + 4*C from by ring]
        exact stepStar_trans (step_stepStar (sA2b0 a C D E)) hih

/-- `R4` tail for the odd-`b` leftover `b = 1`: one `R2` then one `R1`. -/
theorem tail (c d e : ℕ) :
    (⟨0, 1, c+1, d, e+2⟩ : Q) [fm]⊢* ⟨1, 0, c+1, d+2, e⟩ := by
  apply stepStar_trans (step_stepStar (sA2a0 1 c d e))
  exact step_stepStar (sA1 1 0 c (d+1) e)

/-- Final phase: `R4` drains `d` into `b`. -/
theorem p4drain (D : ℕ) : ∀ b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b+D, 0, 0, e⟩ := by
  induction D with
  | zero => intro b e; rw [show b + 0 = b from by ring]; exists 0
  | succ D ih =>
    intro b e
    apply stepStar_trans (step_stepStar (sA4 b D e))
    have h := ih (b+1) e
    rwa [show (b+1) + D = b + (D+1) from by ring] at h

/-! ## The canonical macro. -/

theorem macroStep (b g : ℕ) :
    (⟨0, b, 0, 0, b + 2*g + 3⟩ : Q) [fm]⊢⁺ ⟨0, 2*b+1, 0, 0, 2*b + 2*g + 6⟩ := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' b
  · subst hk
    rw [show 2*k + 2*g + 3 = (2*k + 2*g + 2) + 1 from by ring] at *
    have e0 : (⟨0, 2*k, 0, 0, (2*k + 2*g + 2) + 1⟩ : Q) [fm]⊢
        ⟨0, 2*k, 1, 0, 2*k + 2*g + 2⟩ := sA5 (2*k) (2*k + 2*g + 2)
    have e1 : (⟨0, 2*k, 1, 0, 2*k + 2*g + 2⟩ : Q) [fm]⊢*
        ⟨0, 0, 1+k, 3*k, 2*g + 2⟩ := by
      have h := srPhase k 0 0 0 (2*g + 2)
      rwa [show (0:ℕ) + 2*k = 2*k from by ring, show (0:ℕ) + 1 = 1 from by ring,
           show (2*g + 2) + 2*k = 2*k + 2*g + 2 from by ring,
           show (0:ℕ) + 1 + k = 1 + k from by ring,
           show (0:ℕ) + 3*k = 3*k from by ring] at h
    have e2 : (⟨0, 0, 1+k, 3*k, 2*g + 2⟩ : Q) [fm]⊢*
        ⟨0, 0, 0, 4*k+1, 2*g + 4*k + 6⟩ := by
      have h := drain (0 + 3*(1+k)) 0 (1+k) (3*k) (2*g + 2) (by ring)
        (Or.inr (Or.inl (by omega)))
      rwa [show (3*k) + (1+k) = 4*k+1 from by ring,
           show (2*g + 2) + 3*0 + 4*(1+k) = 2*g + 4*k + 6 from by ring] at h
    have e3 : (⟨0, 0, 0, 4*k+1, 2*g + 4*k + 6⟩ : Q) [fm]⊢*
        ⟨0, 4*k+1, 0, 0, 2*g + 4*k + 6⟩ := by
      have h := p4drain (4*k+1) 0 (2*g + 4*k + 6)
      rwa [show (0:ℕ) + (4*k+1) = 4*k+1 from by ring] at h
    rw [show 2*(2*k)+1 = 4*k+1 from by ring, show 2*(2*k) + 2*g + 6 = 2*g + 4*k + 6 from by ring]
    exact stepPlus_stepStar_stepPlus (step_stepPlus e0)
      (stepStar_trans e1 (stepStar_trans e2 e3))
  · subst hk
    rw [show (2*k+1) + 2*g + 3 = 2*k + 2*g + 4 from by ring,
        show 2*(2*k+1)+1 = 4*k+3 from by ring,
        show 2*(2*k+1) + 2*g + 6 = 2*g + 4*k + 8 from by ring]
    have e0 : (⟨0, 2*k+1, 0, 0, 2*k + 2*g + 4⟩ : Q) [fm]⊢
        ⟨0, 2*k+1, 1, 0, 2*k + 2*g + 3⟩ := by
      have h := sA5 (2*k+1) (2*k + 2*g + 3)
      rwa [show (2*k + 2*g + 3) + 1 = 2*k + 2*g + 4 from by ring] at h
    have e1 : (⟨0, 2*k+1, 1, 0, 2*k + 2*g + 3⟩ : Q) [fm]⊢*
        ⟨0, 1, 1+k, 3*k, 2*g + 3⟩ := by
      have h := srPhase k 1 0 0 (2*g + 3)
      rwa [show (1:ℕ) + 2*k = 2*k+1 from by ring, show (0:ℕ) + 1 = 1 from by ring,
           show (2*g + 3) + 2*k = 2*k + 2*g + 3 from by ring,
           show (0:ℕ) + 1 + k = 1 + k from by ring,
           show (0:ℕ) + 3*k = 3*k from by ring] at h
    have e2 : (⟨0, 1, 1+k, 3*k, 2*g + 3⟩ : Q) [fm]⊢*
        ⟨1, 0, 1+k, 3*k+2, 2*g + 1⟩ := by
      have h := tail k (3*k) (2*g + 1)
      rwa [show k + 1 = 1 + k from by ring, show (2*g + 1) + 2 = 2*g + 3 from by ring] at h
    have e3 : (⟨1, 0, 1+k, 3*k+2, 2*g + 1⟩ : Q) [fm]⊢*
        ⟨0, 0, 0, 4*k+3, 2*g + 4*k + 8⟩ := by
      have h := drain (1 + 3*(1+k)) 1 (1+k) (3*k+2) (2*g + 1) (by ring) (Or.inl (by omega))
      rwa [show (3*k+2) + (1+k) = 4*k+3 from by ring,
           show (2*g + 1) + 3*1 + 4*(1+k) = 2*g + 4*k + 8 from by ring] at h
    have e4 : (⟨0, 0, 0, 4*k+3, 2*g + 4*k + 8⟩ : Q) [fm]⊢*
        ⟨0, 4*k+3, 0, 0, 2*g + 4*k + 8⟩ := by
      have h := p4drain (4*k+3) 0 (2*g + 4*k + 8)
      rwa [show (0:ℕ) + (4*k+3) = 4*k+3 from by ring] at h
    exact stepPlus_stepStar_stepPlus (step_stepPlus e0)
      (stepStar_trans e1 (stepStar_trans e2 (stepStar_trans e3 e4)))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 0, 3⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, p.1, 0, 0, p.1 + 2*p.2 + 3⟩ : Q)) (0, 0)
  intro p
  refine ⟨(2*p.1+1, p.2+1), ?_⟩
  obtain ⟨b, g⟩ := p
  show (⟨0, b, 0, 0, b + 2*g + 3⟩ : Q) [fm]⊢⁺
       ⟨0, 2*b+1, 0, 0, (2*b+1) + 2*(g+1) + 3⟩
  rw [show (2*b+1) + 2*(g+1) + 3 = 2*b + 2*g + 6 from by ring]
  exact macroStep b g

end Sz23_694_unofficial_286
