import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #599: [9/10, 1/21, 4/3, 77/2, 35/11, 2/7]

Vector representation:
```
-1  2 -1  0  0
 0 -1  0 -1  0
 2 -1  0  0  0
-1  0  0  1  1
 0  0  1  1 -1
 1  0  0 -1  0
```

This Fractran program doesn't halt.

The reachable orbit consists of canonical states `⟨a, 0, 0, 0, 0⟩`. One cycle maps
`a ↦ a+1` when `a ≡ 1 (mod 3)` and `a ↦ a+2` when `a ≡ 2 (mod 3)`. From a canonical
state `⟨n,0,0,0,0⟩` the orbit first drains `a` into `d,e` (rule R4), pumps `e` back
into `c,d` (R5) reaching `⟨0,0,n,2n,0⟩`, then super-rounds `R6,R1,R2,R2` each remove
`1` from `c` and `3` from `d`; a short tail drains the residual `(a,b,c)` block via the
`R1`/`R3` interplay, which preserves the invariant `a+2b+3c` and lands on the next
canonical `a`. Starting from `a = 1`, `a` alternates between residues `1` and `2`
modulo `3` and never reaches `a ≡ 0 (mod 3)` (the only residue that would halt), so the
machine runs forever. Two consecutive cycles map `⟨3m+1,0,0,0,0⟩` to `⟨3(m+1)+1,0,0,0,0⟩`.

Author: Claude Opus 4.8
Tokens used: 83916
-/

namespace Sz23_694_unofficial_599

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- R3 chain: drain register `b` into `a`, each step adds 2 to `a`. -/
theorem r3_chain : ∀ b a, (⟨a, b, 0, 0, 0⟩ : Q) [fm]⊢* ⟨a+2*b, 0, 0, 0, 0⟩ := by
  intro b; induction b with
  | zero => intro a; rw [show a+2*0 = a from by ring]; finish
  | succ b ih =>
    intro a
    step fm
    apply stepStar_trans (ih (a+2))
    rw [show a+2*(b+1) = a+2+2*b from by ring]; finish

/-- Phase 1: drain register `a` into `d` and `e` using rule R4. -/
theorem r4_chain : ∀ k d e, (⟨k, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+k, e+k⟩ := by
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
theorem round_phase : ∀ n c d, (⟨0, 0, c+n, d+3*n, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro n; induction n with
  | zero => intro c d; finish
  | succ n ih =>
    intro c d
    rw [show c+(n+1) = (c+n)+1 from by ring, show d+3*(n+1) = (d+3*n)+3 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- Tail drain: the `(a,b,c)` block collapses to a single register via the R1/R3
interplay, preserving the invariant `a+2b+3c`. -/
theorem drain : ∀ c a b, 1 ≤ a + b →
    (⟨a, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨a+2*b+3*c, 0, 0, 0, 0⟩ := by
  intro c; induction c with
  | zero =>
    intro a b _
    rw [show a+2*b+3*0 = a+2*b from by ring]
    exact r3_chain b a
  | succ c ih =>
    intro a b h
    rcases a with _ | a'
    · obtain ⟨b', rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
      step fm; step fm
      have h2 := ih 1 (b'+2) (by omega)
      rw [show 0+2*(b'+1)+3*(c+1) = 1+2*(b'+2)+3*c from by ring]
      exact h2
    · step fm
      have h2 := ih a' (b+2) (by omega)
      rw [show (a'+1)+2*b+3*(c+1) = a'+2*(b+2)+3*c from by ring]
      exact h2

/-- One cycle from an `a ≡ 1 (mod 3)` state: `3m+1 ↦ 3m+2`. -/
theorem cycleA (m : ℕ) : (⟨3*m+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+2, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*m+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*m+1, 3*m+1⟩ := by
    have h := r4_chain (3*m+1) 0 0
    simp only [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, 0, 3*m+1, 3*m+1⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+1, 6*m+2, 0⟩ := by
    have h := r5_chain (3*m+1) 0 (3*m+1)
    rw [Nat.zero_add, show (3*m+1)+(3*m+1) = 6*m+2 from by ring] at h; exact h
  have p3 : (⟨0, 0, 3*m+1, 6*m+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, m+1, 2, 0⟩ := by
    have h := round_phase (2*m) (m+1) 2
    rw [show (m+1)+2*m = 3*m+1 from by ring, show 2+3*(2*m) = 6*m+2 from by ring] at h
    exact h
  have p4 : (⟨0, 0, m+1, 2, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+2, 0, 0, 0, 0⟩ := by
    have s1 : (⟨0, 0, m+1, 2, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, m, 0, 0⟩ := by
      step fm; step fm; step fm; step fm; finish
    have hd := drain m 2 0 (by omega)
    rw [show 2+2*0+3*m = 3*m+2 from by ring] at hd
    exact stepPlus_stepStar_stepPlus s1 hd
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3)) p4

/-- One cycle from an `a ≡ 2 (mod 3)` state: `3m+2 ↦ 3m+4`. -/
theorem cycleB (m : ℕ) : (⟨3*m+2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+4, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*m+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*m+2, 3*m+2⟩ := by
    have h := r4_chain (3*m+2) 0 0
    simp only [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, 0, 3*m+2, 3*m+2⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+2, 6*m+4, 0⟩ := by
    have h := r5_chain (3*m+2) 0 (3*m+2)
    rw [Nat.zero_add, show (3*m+2)+(3*m+2) = 6*m+4 from by ring] at h; exact h
  have p3 : (⟨0, 0, 3*m+2, 6*m+4, 0⟩ : Q) [fm]⊢* ⟨0, 0, m+1, 1, 0⟩ := by
    have h := round_phase (2*m+1) (m+1) 1
    rw [show (m+1)+(2*m+1) = 3*m+2 from by ring, show 1+3*(2*m+1) = 6*m+4 from by ring] at h
    exact h
  have p4 : (⟨0, 0, m+1, 1, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+4, 0, 0, 0, 0⟩ := by
    have s1 : (⟨0, 0, m+1, 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2, m, 0, 0⟩ := by
      step fm; step fm; finish
    have hd := drain m 0 2 (by omega)
    rw [show 0+2*2+3*m = 3*m+4 from by ring] at hd
    exact stepPlus_stepStar_stepPlus s1 hd
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3)) p4

/-- Two cycles map the canonical family to itself: `3m+1 ↦ 3(m+1)+1`. -/
theorem main_trans (m : ℕ) :
    (⟨3*m+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+4, 0, 0, 0, 0⟩ :=
  stepPlus_trans (cycleA m) (cycleB m)

theorem nonhalt : ¬halts fm c₀ := by
  unfold c₀
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ ⟨3*k+1, 0, 0, 0, 0⟩) 0
  intro m
  refine ⟨m+1, ?_⟩
  show (⟨3*m+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(m+1)+1, 0, 0, 0, 0⟩
  rw [show 3*(m+1)+1 = 3*m+4 from by ring]
  exact main_trans m

end Sz23_694_unofficial_599
