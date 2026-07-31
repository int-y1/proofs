import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #582: [8/15, 33/14, 55/2, 49/121, 3/11]

Vector representation:
```
 3 -1 -1  0  0
-1  1  0 -1  1
-1  0  1  0  1
 0  0  0  2 -2
 0  1  0  0 -1
```

This Fractran program doesn't halt.

The orbit funnels into the canonical family `(0,0,c,0,e)` with `c = m+n+1`, `e = 2m+1`,
and each super-cycle triples `e`: from `(0,0,m+n+1,0,2m+1)` the machine reaches
`(0,0,3m+n+3,0,6m+3)`, i.e. `(m,n) ↦ (3m+1,n+1)`. A super-cycle first unpacks `e` into
`d` via `R4` (`m` times) and hands one unit to `b` via `R5`, then drains `b` and `d`
through interleaved `R1,R2` pairs (each pair moves one `c` and one `d`, growing `a` and
`e`), and finally the residue `b` and the loaded `a` are drained by `R3`/`R1` back into
`c`,`e`. Whether `d = 2m` or `c = m+n+1` empties first splits the drain into two regimes,
but both land on the next canonical state; tracking `(m,n)` with a total
canonical→canonical macro shows the machine never halts.

Author: Claude
Tokens used: 160986
-/

namespace Sz23_694_unofficial_582

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+2⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- One R4 step: `(0,0,c,d,e+2) ⊢* (0,0,c,d+2,e)`. -/
theorem r4round : ∀ c d e, (⟨0, 0, c, d, e + 2⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 2, e⟩ := by
  intro c d e; step fm; finish

/-- Phase 1: unpack the odd register `e = 2k+1` into `d` via R4. -/
theorem eUnpack : ∀ k c d, (⟨0, 0, c, d, 2 * k + 1⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 2 * k, 1⟩ := by
  intro k; induction' k with k ih <;> intro c d
  · finish
  · have hr : (⟨0, 0, c, d, 2 * (k + 1) + 1⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 2, 2 * k + 1⟩ := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by ring]
      step fm; finish
    have h := ih c (d + 2)
    rw [show d + 2 * (k + 1) = d + 2 + 2 * k from by ring]
    exact stepStar_trans hr h

/-- One `R1,R2` pair: `(a,1,c+1,d+1,e) ⊢* (a+2,1,c,d,e+1)`. -/
theorem pairRound : ∀ a c d e, (⟨a, 1, c + 1, d + 1, e⟩ : Q) [fm]⊢* ⟨a + 2, 1, c, d, e + 1⟩ := by
  intro a c d e; step fm; step fm; finish

/-- Phase 2a: iterate the `R1,R2` pair `k` times, draining `min(c,d)`. -/
theorem pairChain : ∀ k a c d e,
    (⟨a, 1, c + k, d + k, e⟩ : Q) [fm]⊢* ⟨a + 2 * k, 1, c, d, e + k⟩ := by
  intro k; induction' k with k ih <;> intro a c d e
  · finish
  · have hr : (⟨a, 1, c + (k + 1), d + (k + 1), e⟩ : Q) [fm]⊢* ⟨a + 2, 1, c + k, d + k, e + 1⟩ := by
      rw [show c + (k + 1) = (c + k) + 1 from by ring, show d + (k + 1) = (d + k) + 1 from by ring]
      exact pairRound a (c + k) (d + k) e
    have h := ih (a + 2) c d (e + 1)
    rw [show a + 2 * (k + 1) = a + 2 + 2 * k from by ring, show e + (k + 1) = e + 1 + k from by ring]
    exact stepStar_trans hr h

/-- One R2 step (used when `c = 0`): `(a+1,b,0,k+1,e) ⊢ (a,b+1,0,k,e+1)`. -/
theorem r2Step : ∀ a b k e, (⟨a + 1, b, 0, k + 1, e⟩ : Q) [fm]⊢ ⟨a, b + 1, 0, k, e + 1⟩ := by
  intro a b k e; rcases b with _ | b <;> rfl

/-- Phase 2b (regime B): drain `d` via R2 while growing `b`. -/
theorem r2Drain : ∀ k a b e, (⟨a + k, b, 0, k, e⟩ : Q) [fm]⊢* ⟨a, b + k, 0, 0, e + k⟩ := by
  intro k; induction' k with k ih <;> intro a b e
  · finish
  · have hstep : (⟨a + (k + 1), b, 0, k + 1, e⟩ : Q) [fm]⊢ ⟨a + k, b + 1, 0, k, e + 1⟩ :=
      r2Step (a + k) b k e
    have h := ih a (b + 1) (e + 1)
    rw [show b + (k + 1) = b + 1 + k from by ring, show e + (k + 1) = e + 1 + k from by ring]
    exact stepStar_trans (step_stepStar hstep) h

/-- One `R3,R1` pair (used when `c = d = 0`): `(a+1,b+1,0,0,e) ⊢* (a+3,b,0,0,e+1)`. -/
theorem bStep : ∀ a b e, (⟨a + 1, b + 1, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 3, b, 0, 0, e + 1⟩ := by
  intro a b e; step fm; step fm; finish

/-- Phase 2c (regime B): drain the residue `b` via `R3,R1` pairs. -/
theorem bDrain : ∀ k a e, (⟨a + 1, k, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + 2 * k, 0, 0, 0, e + k⟩ := by
  intro k; induction' k with k ih <;> intro a e
  · finish
  · have hstep : (⟨a + 1, k + 1, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 3, k, 0, 0, e + 1⟩ := bStep a k e
    have h := ih (a + 2) (e + 1)
    rw [show a + 1 + 2 * (k + 1) = a + 2 + 1 + 2 * k from by ring,
      show e + (k + 1) = e + 1 + k from by ring]
    exact stepStar_trans hstep h

/-- Phase 3: drain the loaded `a` register into `c` and `e` via R3. -/
theorem r3Drain : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + a, 0, e + a⟩ := by
  intro a; induction' a with a ih <;> intro c e
  · finish
  · have hstep : (⟨a + 1, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c + 1, 0, e + 1⟩ := by step fm; finish
    have h := ih (c + 1) (e + 1)
    rw [show c + (a + 1) = c + 1 + a from by ring, show e + (a + 1) = e + 1 + a from by ring]
    exact stepStar_trans hstep h

/-- The canonical macro: `(0,0,m+n+1,0,2m+1) ⊢⁺ (0,0,3m+n+3,0,6m+3)`. -/
theorem macroStep : ∀ m n,
    (⟨0, 0, m + n + 1, 0, 2 * m + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * m + n + 3, 0, 6 * m + 3⟩ := by
  intro m n
  have hu' : (⟨0, 0, m + n + 1, 0, 2 * m + 1⟩ : Q) [fm]⊢* ⟨0, 0, m + n + 1, 2 * m, 1⟩ := by
    have h := eUnpack m (m + n + 1) 0
    rwa [Nat.zero_add] at h
  refine stepStar_stepPlus_stepPlus hu' ?_
  step fm
  -- goal: (0,1,m+n+1,2*m,0) ⊢* (0,0,3*m+n+3,0,6*m+3)
  rcases Nat.lt_or_ge (n + 1) m with hlt | hge
  · -- Regime B: m > n+1 (c drains first)
    obtain ⟨s, hs⟩ : ∃ s, m = n + 2 + s := ⟨m - (n + 2), by omega⟩
    subst hs
    rw [show n + 2 + s + n + 1 = 2 * n + s + 3 from by ring,
      show 2 * (n + 2 + s) = 2 * n + 2 * s + 4 from by ring,
      show 3 * (n + 2 + s) + n + 3 = 4 * n + 3 * s + 9 from by ring,
      show 6 * (n + 2 + s) + 3 = 6 * n + 6 * s + 15 from by ring]
    have h1 : (⟨0, 1, 2 * n + s + 3, 2 * n + 2 * s + 4, 0⟩ : Q) [fm]⊢*
        ⟨4 * n + 2 * s + 6, 1, 0, s + 1, 2 * n + s + 3⟩ := by
      have h := pairChain (2 * n + s + 3) 0 0 (s + 1) 0
      simp only [Nat.zero_add] at h
      rw [show (s + 1) + (2 * n + s + 3) = 2 * n + 2 * s + 4 from by ring,
        show 2 * (2 * n + s + 3) = 4 * n + 2 * s + 6 from by ring] at h
      exact h
    have h2 : (⟨4 * n + 2 * s + 6, 1, 0, s + 1, 2 * n + s + 3⟩ : Q) [fm]⊢*
        ⟨4 * n + s + 5, s + 2, 0, 0, 2 * n + 2 * s + 4⟩ := by
      have h := r2Drain (s + 1) (4 * n + s + 5) 1 (2 * n + s + 3)
      rw [show (4 * n + s + 5) + (s + 1) = 4 * n + 2 * s + 6 from by ring,
        show 1 + (s + 1) = s + 2 from by ring,
        show (2 * n + s + 3) + (s + 1) = 2 * n + 2 * s + 4 from by ring] at h
      exact h
    have h3 : (⟨4 * n + s + 5, s + 2, 0, 0, 2 * n + 2 * s + 4⟩ : Q) [fm]⊢*
        ⟨4 * n + 3 * s + 9, 0, 0, 0, 2 * n + 3 * s + 6⟩ := by
      have h := bDrain (s + 2) (4 * n + s + 4) (2 * n + 2 * s + 4)
      rw [show (4 * n + s + 4) + 1 = 4 * n + s + 5 from by ring,
        show (4 * n + s + 4) + 1 + 2 * (s + 2) = 4 * n + 3 * s + 9 from by ring,
        show (2 * n + 2 * s + 4) + (s + 2) = 2 * n + 3 * s + 6 from by ring] at h
      exact h
    have h4 : (⟨4 * n + 3 * s + 9, 0, 0, 0, 2 * n + 3 * s + 6⟩ : Q) [fm]⊢*
        ⟨0, 0, 4 * n + 3 * s + 9, 0, 6 * n + 6 * s + 15⟩ := by
      have h := r3Drain (4 * n + 3 * s + 9) 0 (2 * n + 3 * s + 6)
      rw [show 0 + (4 * n + 3 * s + 9) = 4 * n + 3 * s + 9 from by ring,
        show (2 * n + 3 * s + 6) + (4 * n + 3 * s + 9) = 6 * n + 6 * s + 15 from by ring] at h
      exact h
    exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))
  · -- Regime A: m ≤ n+1 (d drains first)
    obtain ⟨p, hp⟩ : ∃ p, n + 1 = m + p := ⟨n + 1 - m, by omega⟩
    rw [show m + n + 1 = 2 * m + p from by omega, show 3 * m + n + 3 = 4 * m + p + 2 from by omega]
    rcases p with _ | r'
    · -- p = 0 (so m = n+1 ≥ 1)
      simp only [Nat.add_zero]
      obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      rw [show 2 * (q + 1) = 2 * q + 2 from by ring, show 4 * (q + 1) + 2 = 4 * q + 6 from by ring,
        show 6 * (q + 1) + 3 = 6 * q + 9 from by ring]
      have h1 : (⟨0, 1, 2 * q + 2, 2 * q + 2, 0⟩ : Q) [fm]⊢* ⟨4 * q + 4, 1, 0, 0, 2 * q + 2⟩ := by
        have h := pairChain (2 * q + 2) 0 0 0 0
        simp only [Nat.zero_add] at h
        rw [show 2 * (2 * q + 2) = 4 * q + 4 from by ring] at h
        exact h
      have h2 : (⟨4 * q + 4, 1, 0, 0, 2 * q + 2⟩ : Q) [fm]⊢* ⟨4 * q + 6, 0, 0, 0, 2 * q + 3⟩ := by
        step fm; step fm; finish
      have h3 : (⟨4 * q + 6, 0, 0, 0, 2 * q + 3⟩ : Q) [fm]⊢* ⟨0, 0, 4 * q + 6, 0, 6 * q + 9⟩ := by
        have h := r3Drain (4 * q + 6) 0 (2 * q + 3)
        rw [show 0 + (4 * q + 6) = 4 * q + 6 from by ring,
          show (2 * q + 3) + (4 * q + 6) = 6 * q + 9 from by ring] at h
        exact h
      exact stepStar_trans h1 (stepStar_trans h2 h3)
    · -- p = r'+1
      have h1 : (⟨0, 1, 2 * m + (r' + 1), 2 * m, 0⟩ : Q) [fm]⊢* ⟨4 * m, 1, r' + 1, 0, 2 * m⟩ := by
        have h := pairChain (2 * m) 0 (r' + 1) 0 0
        simp only [Nat.zero_add] at h
        rw [show (r' + 1) + 2 * m = 2 * m + (r' + 1) from by ring,
          show 2 * (2 * m) = 4 * m from by ring] at h
        exact h
      have h2 : (⟨4 * m, 1, r' + 1, 0, 2 * m⟩ : Q) [fm]⊢* ⟨4 * m + 3, 0, r', 0, 2 * m⟩ := by
        step fm; finish
      have h3 : (⟨4 * m + 3, 0, r', 0, 2 * m⟩ : Q) [fm]⊢*
          ⟨0, 0, 4 * m + (r' + 1) + 2, 0, 6 * m + 3⟩ := by
        have h := r3Drain (4 * m + 3) r' (2 * m)
        rw [show r' + (4 * m + 3) = 4 * m + (r' + 1) + 2 from by ring,
          show 2 * m + (4 * m + 3) = 6 * m + 3 from by ring] at h
        exact h
      exact stepStar_trans h1 (stepStar_trans h2 h3)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 1, 0, 1⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun x => (⟨0, 0, x.1 + x.2 + 1, 0, 2 * x.1 + 1⟩ : Q)) (0, 0)
  intro i
  obtain ⟨m, n⟩ := i
  refine ⟨(3 * m + 1, n + 1), ?_⟩
  show (⟨0, 0, m + n + 1, 0, 2 * m + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, (3 * m + 1) + (n + 1) + 1, 0, 2 * (3 * m + 1) + 1⟩
  rw [show (3 * m + 1) + (n + 1) + 1 = 3 * m + n + 3 from by ring,
    show 2 * (3 * m + 1) + 1 = 6 * m + 3 from by ring]
  exact macroStep m n

end Sz23_694_unofficial_582
