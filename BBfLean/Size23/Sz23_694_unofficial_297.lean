import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #297: [35/6, 8/55, 77/2, 9/49, 5/7]

Vector representation:
```
-1 -1  1  1  0
 3  0 -1  0 -1
-1  0  0  1  1
 0  2  0 -2  0
 0  0  1 -1  0
```

This Fractran program doesn't halt.

The orbit funnels into the canonical family `(0,0,0,3^N,e_N)`, where `d` triples every
super-cycle: from `(0,0,0,2m+1,m+n+1)` the machine reaches `(0,0,0,6m+3,3m+n+3)`. Each
super-cycle unpacks the odd register `d` into `b` via R4, ships one unit into `a` via
R5/R2, drains `b` through interleaved `R1,R1,R1,R2` super-rounds (`mod 3` remainder tail),
then drains the accumulated `c`/`a` through a combined `R2`/`R3` walk (`R2` while `e ≥ 1`,
`R3` refilling `e` when it hits `0`), landing on the next canonical state with `d` tripled.
Tracking `(m,n)` with `C (m,n) = (0,0,0,2m+1,m+n+1)` and macro `(m,n) ↦ (3m+1,n+1)` gives a
total canonical→canonical step, so it never halts. (Matrix-similar to #292 under the `c↔d`
relabeling, but the R2/R3 priority swap reshapes the endgame into a `c`-drain.)

Author: Claude Opus 4.8
Tokens used: 128778
-/

namespace Sz23_694_unofficial_297

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- One R4 step: `(0,b,0,d+2,e) ⊢* (0,b+2,0,d,e)`. -/
theorem roundA : ∀ b d e, (⟨0, b, 0, d + 2, e⟩ : Q) [fm]⊢* ⟨0, b + 2, 0, d, e⟩ := by
  intro b d e
  step fm
  finish

/-- Phase A: drain the odd register `d = 2k+1` into `b` via R4. -/
theorem iterA : ∀ k b e, (⟨0, b, 0, 2 * k + 1, e⟩ : Q) [fm]⊢* ⟨0, b + 2 * k, 0, 1, e⟩ := by
  intro k
  induction' k with k ih <;> intro b e
  · finish
  · have hround : (⟨0, b, 0, 2 * (k + 1) + 1, e⟩ : Q) [fm]⊢* ⟨0, b + 2, 0, 2 * k + 1, e⟩ := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by ring]
      exact roundA b (2 * k + 1) e
    refine stepStar_trans hround ?_
    have h := ih (b + 2) e
    rw [show b + 2 * (k + 1) = (b + 2) + 2 * k from by ring]
    exact h

/-- One `R1,R1,R1,R2` super-round of the `b`-drain: reduces `b` by 3, `e` by 1,
    grows `c` by 2 and `d` by 3. -/
theorem roundB : ∀ b c d e, (⟨3, b + 3, c, d, e + 1⟩ : Q) [fm]⊢* ⟨3, b, c + 2, d + 3, e⟩ := by
  intro b c d e
  step fm
  step fm
  step fm
  step fm
  finish

/-- Phase B: iterate the `b`-drain super-round `k` times. -/
theorem iterB : ∀ k b c d e,
    (⟨3, b + 3 * k, c, d, e + k⟩ : Q) [fm]⊢* ⟨3, b, c + 2 * k, d + 3 * k, e⟩ := by
  intro k
  induction' k with k ih <;> intro b c d e
  · finish
  · have hround : (⟨3, b + 3 * (k + 1), c, d, e + (k + 1)⟩ : Q) [fm]⊢*
        ⟨3, b + 3 * k, c + 2, d + 3, e + k⟩ := by
      rw [show b + 3 * (k + 1) = (b + 3 * k) + 3 from by ring,
        show e + (k + 1) = (e + k) + 1 from by ring]
      exact roundB (b + 3 * k) c d (e + k)
    refine stepStar_trans hround ?_
    have h := ih b (c + 2) (d + 3) e
    rw [show c + 2 * (k + 1) = (c + 2) + 2 * k from by ring,
      show d + 3 * (k + 1) = (d + 3) + 3 * k from by ring]
    exact h

/-- Pure-R3 drain of `a`: `(a,0,0,d,e) ⊢* (0,0,0,a+d,a+e)`. -/
theorem aDrain : ∀ a d e, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, a + d, a + e⟩ := by
  intro a
  induction' a with a ih <;> intro d e
  · rw [Nat.zero_add, Nat.zero_add]; finish
  · have hstep : (⟨a + 1, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d + 1, e + 1⟩ := by
      step fm; finish
    refine stepStar_trans hstep ?_
    have h := ih (d + 1) (e + 1)
    rw [show (a + 1) + d = a + (d + 1) from by ring,
      show (a + 1) + e = a + (e + 1) from by ring]
    exact h

/-- Combined `c`/`a` drain (`R2` while `e ≥ 1`, `R3` refilling `e` when it is `0`):
    `(a,0,c,d,e) ⊢* (0,0,0,a+3c+d,a+2c+e)` whenever `1 ≤ a + e`. -/
theorem drainCA : ∀ c a d e, 1 ≤ a + e →
    (⟨a, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, a + 3 * c + d, a + 2 * c + e⟩ := by
  intro c
  induction' c with c ih <;> intro a d e hpre
  · have h := aDrain a d e
    rw [show a + 3 * 0 + d = a + d from by ring, show a + 2 * 0 + e = a + e from by ring]
    exact h
  · rcases e with _ | e'
    · -- e = 0, so a ≥ 1: fire R3 (refill e) then R2 (drain c).
      rcases a with _ | a'
      · exact absurd hpre (by omega)
      · have hstep : (⟨a' + 1, 0, c + 1, d, 0⟩ : Q) [fm]⊢* ⟨a' + 3, 0, c, d + 1, 0⟩ := by
          step fm
          step fm
          finish
        refine stepStar_trans hstep ?_
        have h := ih (a' + 3) (d + 1) 0 (by omega)
        rw [show (a' + 1) + 3 * (c + 1) + d = (a' + 3) + 3 * c + (d + 1) from by ring,
          show (a' + 1) + 2 * (c + 1) + 0 = (a' + 3) + 2 * c + 0 from by ring]
        exact h
    · -- e ≥ 1: fire R2 directly.
      have hstep : (⟨a, 0, c + 1, d, e' + 1⟩ : Q) [fm]⊢* ⟨a + 3, 0, c, d, e'⟩ := by
        step fm; finish
      refine stepStar_trans hstep ?_
      have h := ih (a + 3) d e' (by omega)
      rw [show a + 3 * (c + 1) + d = (a + 3) + 3 * c + d from by ring,
        show a + 2 * (c + 1) + (e' + 1) = (a + 3) + 2 * c + e' from by ring]
      exact h

/-- The canonical macro: `(0,0,0,2m+1,m+n+1) ⊢⁺ (0,0,0,6m+3,3m+n+3)`. -/
theorem macroStep : ∀ m n,
    (⟨0, 0, 0, 2 * m + 1, m + n + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * m + 3, 3 * m + n + 3⟩ := by
  intro m n
  -- Phase 1: drain d via R4, one R5, giving (0,2m,1,0,m+n+1).
  have hphase1 : (⟨0, 0, 0, 2 * m + 1, m + n + 1⟩ : Q) [fm]⊢* ⟨0, 2 * m, 1, 0, m + n + 1⟩ := by
    have hA := iterA m 0 (m + n + 1)
    rw [Nat.zero_add] at hA
    refine stepStar_trans hA ?_
    step fm
    finish
  -- Phase 2: R2 pivot to (3,2m,0,0,m+n); this supplies the `⊢⁺` step.
  apply stepStar_stepPlus_stepPlus hphase1
  refine step_stepStar_stepPlus (c₂ := (⟨3, 2 * m, 0, 0, m + n⟩ : Q)) (by rfl) ?_
  -- Phase 3-5: b-drain super-rounds (mod 3 on 2m), remainder R1s, then drainCA.
  have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h3 with h | h | h
  · -- m = 3t: 2m = 6t = 3·(2t) + 0.
    obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t := ⟨m / 3, by omega⟩
    rw [show 2 * (3 * t) = 6 * t from by ring,
      show 6 * (3 * t) + 3 = 18 * t + 3 from by ring,
      show 3 * (3 * t) + n + 3 = 9 * t + n + 3 from by ring]
    have hB : (⟨3, 6 * t, 0, 0, 3 * t + n⟩ : Q) [fm]⊢* ⟨3, 0, 4 * t, 6 * t, t + n⟩ := by
      have h := iterB (2 * t) 0 0 0 (t + n)
      simp only [Nat.zero_add] at h
      rw [show 3 * (2 * t) = 6 * t from by ring, show (t + n) + 2 * t = 3 * t + n from by ring,
        show 2 * (2 * t) = 4 * t from by ring] at h
      exact h
    refine stepStar_trans hB ?_
    have hD := drainCA (4 * t) 3 (6 * t) (t + n) (by omega)
    rw [show 3 + 3 * (4 * t) + 6 * t = 18 * t + 3 from by ring,
      show 3 + 2 * (4 * t) + (t + n) = 9 * t + n + 3 from by ring] at hD
    exact hD
  · -- m = 3t+1: 2m = 6t+2 = 3·(2t) + 2.
    obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 1 := ⟨m / 3, by omega⟩
    rw [show 2 * (3 * t + 1) = 6 * t + 2 from by ring,
      show 6 * (3 * t + 1) + 3 = 18 * t + 9 from by ring,
      show 3 * (3 * t + 1) + n + 3 = 9 * t + n + 6 from by ring]
    have hB : (⟨3, 6 * t + 2, 0, 0, 3 * t + 1 + n⟩ : Q) [fm]⊢*
        ⟨3, 2, 4 * t, 6 * t, t + 1 + n⟩ := by
      have h := iterB (2 * t) 2 0 0 (t + 1 + n)
      simp only [Nat.zero_add] at h
      rw [show 2 + 3 * (2 * t) = 6 * t + 2 from by ring,
        show (t + 1 + n) + 2 * t = 3 * t + 1 + n from by ring,
        show 2 * (2 * t) = 4 * t from by ring, show 3 * (2 * t) = 6 * t from by ring] at h
      exact h
    refine stepStar_trans hB ?_
    have hrem : (⟨3, 2, 4 * t, 6 * t, t + 1 + n⟩ : Q) [fm]⊢* ⟨1, 0, 4 * t + 2, 6 * t + 2, t + 1 + n⟩ := by
      step fm
      step fm
      finish
    refine stepStar_trans hrem ?_
    have hD := drainCA (4 * t + 2) 1 (6 * t + 2) (t + 1 + n) (by omega)
    rw [show 1 + 3 * (4 * t + 2) + (6 * t + 2) = 18 * t + 9 from by ring,
      show 1 + 2 * (4 * t + 2) + (t + 1 + n) = 9 * t + n + 6 from by ring] at hD
    exact hD
  · -- m = 3t+2: 2m = 6t+4 = 3·(2t+1) + 1.
    obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 2 := ⟨m / 3, by omega⟩
    rw [show 2 * (3 * t + 2) = 6 * t + 4 from by ring,
      show 6 * (3 * t + 2) + 3 = 18 * t + 15 from by ring,
      show 3 * (3 * t + 2) + n + 3 = 9 * t + n + 9 from by ring]
    have hB : (⟨3, 6 * t + 4, 0, 0, 3 * t + 2 + n⟩ : Q) [fm]⊢*
        ⟨3, 1, 4 * t + 2, 6 * t + 3, t + 1 + n⟩ := by
      have h := iterB (2 * t + 1) 1 0 0 (t + 1 + n)
      simp only [Nat.zero_add] at h
      rw [show 1 + 3 * (2 * t + 1) = 6 * t + 4 from by ring,
        show (t + 1 + n) + (2 * t + 1) = 3 * t + 2 + n from by ring,
        show 2 * (2 * t + 1) = 4 * t + 2 from by ring,
        show 3 * (2 * t + 1) = 6 * t + 3 from by ring] at h
      exact h
    refine stepStar_trans hB ?_
    have hrem : (⟨3, 1, 4 * t + 2, 6 * t + 3, t + 1 + n⟩ : Q) [fm]⊢*
        ⟨2, 0, 4 * t + 3, 6 * t + 4, t + 1 + n⟩ := by
      step fm
      finish
    refine stepStar_trans hrem ?_
    have hD := drainCA (4 * t + 3) 2 (6 * t + 4) (t + 1 + n) (by omega)
    rw [show 2 + 3 * (4 * t + 3) + (6 * t + 4) = 18 * t + 15 from by ring,
      show 2 + 2 * (4 * t + 3) + (t + 1 + n) = 9 * t + n + 9 from by ring] at hD
    exact hD

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 1, 1⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun x => (⟨0, 0, 0, 2 * x.1 + 1, x.1 + x.2 + 1⟩ : Q)) (0, 0)
  intro i
  obtain ⟨m, n⟩ := i
  refine ⟨(3 * m + 1, n + 1), ?_⟩
  show (⟨0, 0, 0, 2 * m + 1, m + n + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 2 * (3 * m + 1) + 1, (3 * m + 1) + (n + 1) + 1⟩
  rw [show 2 * (3 * m + 1) + 1 = 6 * m + 3 from by ring,
    show (3 * m + 1) + (n + 1) + 1 = 3 * m + n + 3 from by ring]
  exact macroStep m n

end Sz23_694_unofficial_297
