import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #314: [4/15, 1/14, 9/2, 77/3, 35/11, 3/7]

Vector representation:
```
 2 -1 -1  0  0
-1  0  0 -1  0
-1  2  0  0  0
 0 -1  0  1  1
 0  0  1  1 -1
 0  1  0 -1  0
```

This Fractran program doesn't halt.

The reachable orbit consists of canonical states `⟨0, B, 0, 0, 0⟩`. Each cycle pumps
`b` into `d`/`e` (rule R4), transfers `e` back into `c`/`d` (rule R5), runs an
`R6,R1,R2,R2` round that removes `(1,3)` from `(c,d)`, and finally drains the remaining
`(a,c)` into `b` via the `R1`/`R3` interplay whose net effect is
`b ↦ 2a + b + 3c`. One cycle maps `B ↦ B+2` when `B ≡ 2 (mod 3)` and `B ↦ B+1` when
`B ≡ 1 (mod 3)`. Starting from `B = 2`, the value alternates between residues `2` and `1`
modulo `3` and never reaches `B ≡ 0 (mod 3)` (the only residue that would halt), so the
machine runs forever. Two consecutive cycles therefore map `⟨0, 3k+2, 0, 0, 0⟩` to
`⟨0, 3(k+1)+2, 0, 0, 0⟩`.

Author: Claude
Tokens used: 83257
-/

namespace Sz23_694_unofficial_314

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase 1: drain register `b` into `d` and `e` using rule R4. -/
theorem r4_chain : ∀ k d e, (⟨0, k, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+k, e+k⟩ := by
  intro k; induction k with
  | zero => intro d e; finish
  | succ k ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+1) (e+1))
    rw [show d+1+k = d+(k+1) from by ring, show e+1+k = e+(k+1) from by ring]; finish

/-- Phase 2: pump register `e` into `c` and `d` using rule R5. -/
theorem r5_chain : ∀ k c d, (⟨0, 0, c, d, k⟩ : Q) [fm]⊢* ⟨0, 0, c+k, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; finish
  | succ k ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+1))
    rw [show c+1+k = c+(k+1) from by ring, show d+1+k = d+(k+1) from by ring]; finish

/-- Phase 3 rounds: each round R6,R1,R2,R2 removes 1 from `c` and 3 from `d`. -/
theorem round_c : ∀ n c d, (⟨0, 0, c+n, d+3*n, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro n; induction n with
  | zero => intro c d; finish
  | succ k ih =>
    intro c d
    rw [show c+(k+1) = (c+k)+1 from by ring, show d+3*(k+1) = (d+3*k)+3 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- Final drain: the `R1`/`R3` interplay empties `a` and `c` into `b`, with net effect
`b ↦ 2a + b + 3c`. The invariant `1 ≤ a + b` (preserved by every step) keeps the orbit
away from the dead state `⟨0, 0, c, 0, 0⟩` with `c ≥ 1`. -/
theorem drain : ∀ M a b c, a + 3*c = M → 1 ≤ a + b →
    (⟨a, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 2*a+b+3*c, 0, 0, 0⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b c hM hab
  rcases c with _ | c'
  · rcases a with _ | a'
    · rw [show 2*0+b+3*0 = b from by ring]; finish
    · step fm
      rw [show 2*(a'+1)+b+3*0 = 2*a'+(b+2)+3*0 from by ring]
      exact ih (a'+3*0) (by omega) a' (b+2) 0 rfl (by omega)
  · rcases b with _ | b'
    · rcases a with _ | a'
      · exfalso; omega
      · step fm
        rw [show 2*(a'+1)+0+3*(c'+1) = 2*a'+2+3*(c'+1) from by ring]
        exact ih (a'+3*(c'+1)) (by omega) a' 2 (c'+1) rfl (by omega)
    · step fm
      rw [show 2*a+(b'+1)+3*(c'+1) = 2*(a+2)+b'+3*c' from by ring]
      exact ih ((a+2)+3*c') (by omega) (a+2) b' c' rfl (by omega)

/-- One cycle from a `B ≡ 2 (mod 3)` state: `3m+2 ↦ 3m+4`. -/
theorem cycleA (m : ℕ) : (⟨0, 3*m+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+4, 0, 0, 0⟩ := by
  have p1 : (⟨0, 3*m+2, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*m+2, 3*m+2⟩ := by
    have h := r4_chain (3*m+2) 0 0
    simp only [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, 0, 3*m+2, 3*m+2⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+2, 6*m+4, 0⟩ := by
    have h := r5_chain (3*m+2) 0 (3*m+2)
    simp only [Nat.zero_add] at h
    rw [show (3*m+2)+(3*m+2) = 6*m+4 from by ring] at h; exact h
  have p3 : (⟨0, 0, 3*m+2, 6*m+4, 0⟩ : Q) [fm]⊢* ⟨0, 0, m+1, 1, 0⟩ := by
    have h := round_c (2*m+1) (m+1) 1
    rw [show (m+1)+(2*m+1) = 3*m+2 from by ring,
        show 1+3*(2*m+1) = 6*m+4 from by ring] at h
    exact h
  have p4 : (⟨0, 0, m+1, 1, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, m, 0, 0⟩ := by
    step fm; step fm; finish
  have p5 : (⟨2, 0, m, 0, 0⟩ : Q) [fm]⊢* ⟨0, 3*m+4, 0, 0, 0⟩ := by
    have h := drain (2+3*m) 2 0 m rfl (by omega)
    rw [show 2*2+0+3*m = 3*m+4 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus
    (stepStar_trans p1 (stepStar_trans p2 p3)) (stepPlus_stepStar_stepPlus p4 p5)

/-- One cycle from a `B ≡ 1 (mod 3)` state: `3m+4 ↦ 3m+5`. -/
theorem cycleB (m : ℕ) : (⟨0, 3*m+4, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+5, 0, 0, 0⟩ := by
  have p1 : (⟨0, 3*m+4, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*m+4, 3*m+4⟩ := by
    have h := r4_chain (3*m+4) 0 0
    simp only [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, 0, 3*m+4, 3*m+4⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+4, 6*m+8, 0⟩ := by
    have h := r5_chain (3*m+4) 0 (3*m+4)
    simp only [Nat.zero_add] at h
    rw [show (3*m+4)+(3*m+4) = 6*m+8 from by ring] at h; exact h
  have p3 : (⟨0, 0, 3*m+4, 6*m+8, 0⟩ : Q) [fm]⊢* ⟨0, 0, m+2, 2, 0⟩ := by
    have h := round_c (2*m+2) (m+2) 2
    rw [show (m+2)+(2*m+2) = 3*m+4 from by ring,
        show 2+3*(2*m+2) = 6*m+8 from by ring] at h
    exact h
  have p4 : (⟨0, 0, m+2, 2, 0⟩ : Q) [fm]⊢⁺ ⟨2, 1, m, 0, 0⟩ := by
    step fm; step fm; step fm; step fm; step fm; finish
  have p5 : (⟨2, 1, m, 0, 0⟩ : Q) [fm]⊢* ⟨0, 3*m+5, 0, 0, 0⟩ := by
    have h := drain (2+3*m) 2 1 m rfl (by omega)
    rw [show 2*2+1+3*m = 3*m+5 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus
    (stepStar_trans p1 (stepStar_trans p2 p3)) (stepPlus_stepStar_stepPlus p4 p5)

/-- Two cycles map the canonical family to itself: `3m+2 ↦ 3(m+1)+2`. -/
theorem main_trans (m : ℕ) :
    (⟨0, 3*m+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+5, 0, 0, 0⟩ :=
  stepPlus_trans (cycleA m) (cycleB m)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 2, 0, 0, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ ⟨0, 3*k+2, 0, 0, 0⟩) 0
  intro m
  refine ⟨m+1, ?_⟩
  show (⟨0, 3*m+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*(m+1)+2, 0, 0, 0⟩
  rw [show 3*(m+1)+2 = 3*m+5 from by ring]
  exact main_trans m

end Sz23_694_unofficial_314
