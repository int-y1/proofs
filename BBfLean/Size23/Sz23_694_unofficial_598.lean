import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #598: [9/10, 1/21, 4/3, 539/2, 50/77]

Vector representation:
```
-1  2 -1  0  0
 0 -1  0 -1  0
 2 -1  0  0  0
-1  0  0  2  1
 1  0  2 -1 -1
```

This Fractran program doesn't halt.

The orbit settles into canonical states `(a, 0, 0, 0, e)`. Register `a` runs
through values that are never a multiple of `3`, alternating between the classes
`a ≡ 2` and `a ≡ 1 (mod 3)`. From `a = 3m+2` the machine reaches `a = 6m+10`
(class `≡ 1`), and from `a = 3p+1` it reaches `a = 6p+5` (class `≡ 2`), so `a`
grows without bound. Each macro-step first pours `a` into `d` (doubled) and `e`
via `R4`, drains `d` back into `c` in `R5,R1,R2,R2` rounds, and finally refills
`a` via an `R1`/`R3` interleaving that conserves the quantity `a + 2b + 3c`;
because that quantity is positive and `a` strictly grows, the machine never halts.

Author: Claude Opus 4.8
Tokens used: 140485
-/

namespace Sz23_694_unofficial_598

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b, c+2, d, e⟩
  | _ => none

/-- Phase A: rule R4 drains register `a` into `d` (doubled) and `e`. -/
theorem phaseA : ∀ n d e, (⟨n, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 2*n, e + n⟩ := by
  intro n; induction n with
  | zero => intro d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+2) (e+1))
    rw [show (d+2)+2*n = d+2*(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]; finish

/-- One drain round (R5,R1,R2,R2) removes 3 from `d` and 1 from `e`, adding 1 to `c`. -/
theorem phaseB_round (c d e : ℕ) : (⟨0, 0, c, d+3, e+1⟩ : Q) [fm]⊢* ⟨0, 0, c+1, d, e⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Repeated drain rounds bring `d` and `e` down together while raising `c`. -/
theorem phaseB_chain : ∀ m c d e, (⟨0, 0, c, d + 3*m, e + m⟩ : Q) [fm]⊢* ⟨0, 0, c + m, d, e⟩ := by
  intro m; induction m with
  | zero => intro c d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro c d e
    rw [show d+3*(m+1) = (d+3*m)+3 from by ring, show e+(m+1) = (e+m)+1 from by ring]
    apply stepStar_trans (phaseB_round c (d+3*m) (e+m))
    apply stepStar_trans (ih (c+1) d e)
    rw [show (c+1)+m = c+(m+1) from by ring]; finish

/-- Tail for the remainder-1 case (R5,R1): `(0,0,K,1,E+1) → (0,2,K+1,0,E)`. -/
theorem tail1 (K E : ℕ) : (⟨0, 0, K, 1, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 2, K+1, 0, E⟩ := by
  execute fm 2

/-- Tail for the remainder-2 case (R5,R1,R2,R3): `(0,0,K,2,E+1) → (2,0,K+1,0,E)`. -/
theorem tail2 (K E : ℕ) : (⟨0, 0, K, 2, E+1⟩ : Q) [fm]⊢⁺ ⟨2, 0, K+1, 0, E⟩ := by
  execute fm 4

/-- Single R1 step (fires while `a ≥ 1` and `c ≥ 1`, `d = 0`). -/
theorem stepR1 (a b c e : ℕ) : (⟨a+1, b, c+1, 0, e⟩ : Q) [fm]⊢ ⟨a, b+2, c, 0, e⟩ := rfl

/-- Single R3 step at `a = 0` (fires while `c ≥ 1` blocks R1 only via `a = 0`). -/
theorem stepR3_a0 (b c e : ℕ) : (⟨0, b+1, c, 0, e⟩ : Q) [fm]⊢ ⟨2, b, c, 0, e⟩ := rfl

/-- Single R3 step at `c = 0` (R1 cannot fire since `c = 0`). -/
theorem stepR3_c0 (a b e : ℕ) : (⟨a, b+1, 0, 0, e⟩ : Q) [fm]⊢ ⟨a+2, b, 0, 0, e⟩ := by
  rcases a with _ | a <;> rfl

/-- Final refill drain: the `R1`/`R3` interleaving conserves `a + 2b + 3c` and drains
`b` and `c` fully into `a`, provided `a + 2b ≥ 1` (so the dead state `(0,0,c,0,e)` with
`c ≥ 1` is never reached). Proven by strong induction on the measure `b + 3c`. -/
theorem finalDrain : ∀ N a b c e, b + 3*c = N → 1 ≤ a + 2*b →
    (⟨a, b, c, 0, e⟩ : Q) [fm]⊢* ⟨a + 2*b + 3*c, 0, 0, 0, e⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b c e hN hpos
  rcases c with _ | c'
  · rcases b with _ | b'
    · simp only [Nat.mul_zero, Nat.add_zero]; finish
    · have s := stepR3_c0 a b' e
      have h := ih (b' + 3*0) (by omega) (a+2) b' 0 e (by ring) (by omega)
      rw [show (a+2) + 2*b' + 3*0 = a + 2*(b'+1) + 3*0 from by ring] at h
      exact stepStar_trans (step_stepStar s) h
  · rcases a with _ | a'
    · rcases b with _ | b'
      · omega
      · have s := stepR3_a0 b' (c'+1) e
        have h := ih (b' + 3*(c'+1)) (by omega) 2 b' (c'+1) e (by ring) (by omega)
        rw [show 2 + 2*b' + 3*(c'+1) = 0 + 2*(b'+1) + 3*(c'+1) from by ring] at h
        exact stepStar_trans (step_stepStar s) h
    · have s := stepR1 a' b c' e
      have h := ih ((b+2) + 3*c') (by omega) a' (b+2) c' e (by ring) (by omega)
      rw [show a' + 2*(b+2) + 3*c' = (a'+1) + 2*b + 3*(c'+1) from by ring] at h
      exact stepStar_trans (step_stepStar s) h

/-- Canonical step from `a = 3m+2`: reaches `a = 6m+10` (class `≡ 1`). -/
theorem transM2 (m e : ℕ) : (⟨3*m+2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6*m+10, 0, 0, 0, m+e⟩ := by
  have p1 : (⟨3*m+2, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*m+4, e+(3*m+2)⟩ := by
    have h := phaseA (3*m+2) 0 e
    rwa [show (0:ℕ) + 2*(3*m+2) = 6*m+4 from by ring] at h
  have p2 : (⟨0, 0, 0, 6*m+4, e+(3*m+2)⟩ : Q) [fm]⊢* ⟨0, 0, 2*m+1, 1, e+m+1⟩ := by
    have h := phaseB_chain (2*m+1) 0 1 (e+m+1)
    rwa [show 1 + 3*(2*m+1) = 6*m+4 from by ring, show (e+m+1)+(2*m+1) = e+(3*m+2) from by ring,
      show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at h
  have p3 : (⟨0, 0, 2*m+1, 1, e+m+1⟩ : Q) [fm]⊢⁺ ⟨0, 2, 2*m+2, 0, e+m⟩ := by
    have h := tail1 (2*m+1) (e+m)
    rwa [show (e+m)+1 = e+m+1 from by ring, show (2*m+1)+1 = 2*m+2 from by ring] at h
  have p4 : (⟨0, 2, 2*m+2, 0, e+m⟩ : Q) [fm]⊢* ⟨6*m+10, 0, 0, 0, e+m⟩ := by
    have h := finalDrain (2 + 3*(2*m+2)) 0 2 (2*m+2) (e+m) (by ring) (by omega)
    rwa [show 0 + 2*2 + 3*(2*m+2) = 6*m+10 from by ring] at h
  have hfin := stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)
  rwa [show e+m = m+e from by ring] at hfin

/-- Canonical step from `a = 3p+1`: reaches `a = 6p+5` (class `≡ 2`). -/
theorem transM1 (p e : ℕ) : (⟨3*p+1, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6*p+5, 0, 0, 0, p+e⟩ := by
  have p1 : (⟨3*p+1, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*p+2, e+(3*p+1)⟩ := by
    have h := phaseA (3*p+1) 0 e
    rwa [show (0:ℕ) + 2*(3*p+1) = 6*p+2 from by ring] at h
  have p2 : (⟨0, 0, 0, 6*p+2, e+(3*p+1)⟩ : Q) [fm]⊢* ⟨0, 0, 2*p, 2, e+p+1⟩ := by
    have h := phaseB_chain (2*p) 0 2 (e+p+1)
    rwa [show 2 + 3*(2*p) = 6*p+2 from by ring, show (e+p+1)+(2*p) = e+(3*p+1) from by ring,
      show (0:ℕ)+(2*p) = 2*p from by ring] at h
  have p3 : (⟨0, 0, 2*p, 2, e+p+1⟩ : Q) [fm]⊢⁺ ⟨2, 0, 2*p+1, 0, e+p⟩ := by
    have h := tail2 (2*p) (e+p)
    rwa [show (e+p)+1 = e+p+1 from by ring, show (2*p)+1 = 2*p+1 from by ring] at h
  have p4 : (⟨2, 0, 2*p+1, 0, e+p⟩ : Q) [fm]⊢* ⟨6*p+5, 0, 0, 0, e+p⟩ := by
    have h := finalDrain (0 + 3*(2*p+1)) 2 0 (2*p+1) (e+p) (by ring) (by omega)
    rwa [show 2 + 2*0 + 3*(2*p+1) = 6*p+5 from by ring] at h
  have hfin := stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)
  rwa [show e+p = p+e from by ring] at hfin

/-- Two canonical steps map the family `a = 3m+2` back to itself with `m ↦ 4m+7`. -/
theorem main_trans (m e : ℕ) :
    (⟨3*m+2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨3*(4*m+7)+2, 0, 0, 0, e+(3*m+3)⟩ := by
  have h1 := transM2 m e
  have h2 := transM1 (2*m+3) (m+e)
  rw [show 3*(2*m+3)+1 = 6*m+10 from by ring, show 6*(2*m+3)+5 = 3*(4*m+7)+2 from by ring,
    show (2*m+3)+(m+e) = e+(3*m+3) from by ring] at h2
  exact stepPlus_trans h1 h2

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨5, 0, 0, 0, 0⟩ : Q)) (by execute fm 8)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨3*p.1+2, 0, 0, 0, p.2⟩ : Q)) (1, 0)
  intro p
  exact ⟨(4*p.1+7, p.2+(3*p.1+3)), main_trans p.1 p.2⟩

end Sz23_694_unofficial_598
