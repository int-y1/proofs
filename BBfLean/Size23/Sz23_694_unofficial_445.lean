import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #445: [63/10, 28/33, 77/2, 5/49, 3/7]

Vector representation:
```
-1  2 -1  1  0
 2 -1  0  1 -1
-1  0  0  1  1
 0  0  1 -2  0
 0  1  0 -1  0
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states `(a, 0, 0, d, 0)` for which `a + d` is
always a power of `3`, tripling each round. Parameterizing these as
`Cf n s = (n+2+s, 0, 0, n+3+3s, 0)`, each macro round runs five phases: an `a`→`d,e`
transfer chain (rule 3), an odd-`d` drain into `c` (rules 4/5), a coupled `c`/`e`
odometer (rules 2/1/1, split on the parity of `c = n+2+2s`), a residual `e`-drain
(rule 2), and a `b`-drain (rules 3/2). Together they carry
`Cf n s ⊢⁺ Cf (n+1) (n+2+3s)`. Since this macro is total over all `(n, s)`, the
machine never halts, bootstrapping from `c₀` (12 steps) to `Cf 2 0 = (4,0,0,5,0)`.

Author: Claude (Opus 4.8)
Tokens used: 116319
-/

namespace Sz23_694_unofficial_445

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Rule 1 (`a≥1, c≥1`). -/
theorem hR1 (a b c d e : ℕ) : fm ⟨a+1,b,c+1,d,e⟩ = some ⟨a,b+2,c,d+1,e⟩ := rfl

/-- Rule 2 with `a = 0` (so rule 1 cannot fire), regardless of the symbolic `c`. -/
theorem hR2a0 (b c d e : ℕ) : fm ⟨0,b+1,c,d,e+1⟩ = some ⟨2,b,c,d+1,e⟩ := rfl

/-- Rule 2 with `c = 0` (so rule 1 cannot fire), regardless of the symbolic `a`. -/
theorem hR2c (a b d e : ℕ) : fm ⟨a,b+1,0,d,e+1⟩ = some ⟨a+2,b,0,d+1,e⟩ := by
  rcases a with _ | a <;> rfl

/-- Rule 3 with `b = c = 0`. -/
theorem hR3phaseA (a d e : ℕ) : fm ⟨a+1,0,0,d,e⟩ = some ⟨a,0,0,d+1,e+1⟩ := by
  rcases e with _ | e <;> rfl

/-- Rule 3 with `c = e = 0`, regardless of the symbolic `b`. -/
theorem hR3D (a b d : ℕ) : fm ⟨a+1,b,0,d,0⟩ = some ⟨a,b,0,d+1,1⟩ := by
  rcases b with _ | b <;> rfl

/-- Rule 4 with `a = b = 0`. -/
theorem hR4 (C d e : ℕ) : fm ⟨0,0,C,d+2,e⟩ = some ⟨0,0,C+1,d,e⟩ := rfl

/-- Rule 5 with `a = b = 0`, `d = 1`. -/
theorem hR5 (C e : ℕ) : fm ⟨0,0,C,1,e⟩ = some ⟨0,1,C,0,e⟩ := rfl

/-- Phase A: rule-3 transfer chain draining `a` into `d` and `e`. -/
theorem phaseA : ∀ a d e, (⟨a,0,0,d,e⟩:Q) [fm]⊢* ⟨0,0,0,d+a,e+a⟩ := by
  intro a; induction' a with a ih <;> intro d e
  · rw [show d+0=d from rfl, show e+0=e from rfl]; finish
  · apply stepStar_trans (step_stepStar (hR3phaseA a d e))
    have h := ih (d+1) (e+1)
    rw [show (d+1)+a=d+(a+1) from by ring, show (e+1)+a=e+(a+1) from by ring] at h
    exact h

/-- Phase B: rule-4 chain converting odd `d` into `c`, then rule 5. -/
theorem phaseB : ∀ k C e, (⟨0,0,C,2*k+1,e⟩:Q) [fm]⊢⁺ ⟨0,1,C+k,0,e⟩ := by
  intro k; induction' k with k ih <;> intro C e
  · rw [show 2*0+1=1 from by ring, show C+0=C from rfl]
    exact step_stepPlus (hR5 C e)
  · rw [show 2*(k+1)+1=(2*k+1)+2 from by ring]
    apply step_stepPlus_stepPlus (hR4 C (2*k+1) e)
    have h := ih (C+1) e
    rw [show (C+1)+k=C+(k+1) from by ring] at h
    exact h

/-- Odometer super-round (rules 2,1,1): drains `c` by `2` and `e` by `1` per round. -/
theorem oloop : ∀ t b d e C, (⟨0,b+1,C+2*t,d,e+t⟩:Q) [fm]⊢* ⟨0,b+1+3*t,C,d+3*t,e⟩ := by
  intro t; induction' t with t ih <;> intro b d e C
  · rw [show C+2*0=C from by ring, show e+0=e from by ring,
        show b+1+3*0=b+1 from by ring, show d+3*0=d from by ring]; finish
  · rw [show C+2*(t+1)=C+2*t+2 from by ring, show e+(t+1)=e+t+1 from by ring,
        show b+1+3*(t+1)=b+4+3*t from by ring, show d+3*(t+1)=d+3+3*t from by ring]
    apply stepStar_trans (step_stepStar (hR2a0 b (C+2*t+2) d (e+t)))
    apply stepStar_trans (step_stepStar (hR1 1 b (C+2*t+1) (d+1) (e+t)))
    apply stepStar_trans (step_stepStar (hR1 0 (b+2) (C+2*t) (d+2) (e+t)))
    exact ih (b+3) (d+3) e C

/-- Residual `e`-drain via rule 2 while `c = 0`. -/
theorem eloop : ∀ E a b d, (⟨a,b+E,0,d,E⟩:Q) [fm]⊢* ⟨a+2*E,b,0,d+E,0⟩ := by
  intro E; induction' E with E ih <;> intro a b d
  · rw [show b+0=b from rfl, show a+2*0=a from by ring, show d+0=d from rfl]; finish
  · rw [show b+(E+1)=(b+E)+1 from by ring, show a+2*(E+1)=(a+2)+2*E from by ring,
        show d+(E+1)=(d+1)+E from by ring]
    apply stepStar_trans (step_stepStar (hR2c a (b+E) d E))
    exact ih (a+2) b (d+1)

/-- Phase D: `b`-drain via (rule 3, rule 2) pairs, `a`←`b`, `d`←`2b`. -/
theorem phaseD : ∀ B a d, (⟨a+1,B,0,d,0⟩:Q) [fm]⊢* ⟨a+1+B,0,0,d+2*B,0⟩ := by
  intro B; induction' B with B ih <;> intro a d
  · rw [show a+1+0=a+1 from rfl, show d+2*0=d from by ring]; finish
  · apply stepStar_trans (step_stepStar (hR3D a (B+1) d))
    apply stepStar_trans (step_stepStar (hR2c a B (d+1) 0))
    have h := ih (a+1) (d+2)
    rw [show (a+1)+1+B=a+1+(B+1) from by ring, show (d+2)+2*B=d+2*(B+1) from by ring] at h
    exact h

/-- The macro round: `Cf n s ⊢⁺ Cf (n+1) (n+2+3s)`, total over all `(n, s)`. -/
theorem main (n s : ℕ) :
    (⟨n+2+s,0,0,n+3+3*s,0⟩:Q) [fm]⊢⁺ ⟨2*n+5+3*s,0,0,4*n+10+9*s,0⟩ := by
  have hA := phaseA (n+2+s) (n+3+3*s) 0
  rw [show (n+3+3*s)+(n+2+s)=2*(n+2+2*s)+1 from by ring,
      show 0+(n+2+s)=n+2+s from by ring] at hA
  have hB := phaseB (n+2+2*s) 0 (n+2+s)
  rw [show (0:ℕ)+(n+2+2*s)=n+2+2*s from by ring] at hB
  refine stepStar_stepPlus_stepPlus hA (stepPlus_stepStar_stepPlus hB ?_)
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · subst hm
    have hO := oloop (m+1+s) 0 0 (m+1) 0
    rw [show (0:ℕ)+1=1 from rfl, show (0:ℕ)+2*(m+1+s)=2*m+2+2*s from by ring,
        show (m+1)+(m+1+s)=2*m+2+s from by ring,
        show (0:ℕ)+1+3*(m+1+s)=3*m+4+3*s from by ring,
        show (0:ℕ)+3*(m+1+s)=3*m+3+3*s from by ring] at hO
    apply stepStar_trans hO
    have hE := eloop (m+1) 0 (2*m+3+3*s) (3*m+3+3*s)
    rw [show (2*m+3+3*s)+(m+1)=3*m+4+3*s from by ring,
        show (0:ℕ)+2*(m+1)=2*m+2 from by ring,
        show (3*m+3+3*s)+(m+1)=4*m+4+3*s from by ring] at hE
    apply stepStar_trans hE
    have hD := phaseD (2*m+3+3*s) (2*m+1) (4*m+4+3*s)
    rw [show (2*m+1)+1=2*m+2 from by ring,
        show (2*m+1)+1+(2*m+3+3*s)=2*(2*m)+5+3*s from by ring,
        show (4*m+4+3*s)+2*(2*m+3+3*s)=4*(2*m)+10+9*s from by ring] at hD
    exact hD
  · subst hm
    have hO := oloop (m+1+s) 0 0 (m+2) 1
    rw [show (0:ℕ)+1=1 from rfl, show (1:ℕ)+2*(m+1+s)=2*m+1+2+2*s from by ring,
        show (m+2)+(m+1+s)=2*m+1+2+s from by ring,
        show (0:ℕ)+1+3*(m+1+s)=3*m+3+3*s+1 from by ring,
        show (0:ℕ)+3*(m+1+s)=3*m+3+3*s from by ring] at hO
    apply stepStar_trans hO
    apply stepStar_trans (step_stepStar (hR2a0 (3*m+3+3*s) 1 (3*m+3+3*s) (m+1)))
    apply stepStar_trans (step_stepStar (hR1 1 (3*m+3+3*s) 0 (3*m+3+3*s+1) (m+1)))
    rw [show 3*m+3+3*s+2=3*m+5+3*s from by ring]
    have hE := eloop (m+1) 1 (2*m+4+3*s) (3*m+5+3*s)
    rw [show (2*m+4+3*s)+(m+1)=3*m+5+3*s from by ring,
        show (1:ℕ)+2*(m+1)=2*m+3 from by ring,
        show (3*m+5+3*s)+(m+1)=4*m+6+3*s from by ring] at hE
    apply stepStar_trans hE
    have hD := phaseD (2*m+4+3*s) (2*m+2) (4*m+6+3*s)
    rw [show (2*m+2)+1=2*m+3 from by ring,
        show (2*m+2)+1+(2*m+4+3*s)=2*(2*m+1)+5+3*s from by ring,
        show (4*m+6+3*s)+2*(2*m+4+3*s)=4*(2*m+1)+10+9*s from by ring] at hD
    exact hD

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨4,0,0,5,0⟩) (by execute fm 12)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun i => ⟨i.1+2+i.2,0,0,i.1+3+3*i.2,0⟩) (2,0)
  intro i
  obtain ⟨n, s⟩ := i
  refine ⟨(n+1, n+2+3*s), ?_⟩
  simp only []
  rw [show (n+1)+2+(n+2+3*s) = 2*n+5+3*s from by ring,
      show (n+1)+3+3*(n+2+3*s) = 4*n+10+9*s from by ring]
  exact main n s
