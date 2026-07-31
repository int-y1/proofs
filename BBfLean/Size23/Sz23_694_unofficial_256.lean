import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #256: [28/15, 63/22, 35/2, 11/49, 3/7]

Vector representation:
```
 2 -1 -1  1  0
-1  2  0  1 -1
-1  0  1  1  0
 0  0  0 -2  1
 0  1  0 -1  0
```

This Fractran program doesn't halt.

The reachable orbit visits a family of canonical states `(a, 0, 0, d, 0)` for which
`a + d` is always a power of `3`; the step index triples each round (`s ↦ 3s+3`).
Parameterizing these states as `Cf n s = (n+2+s, 0, 0, n+3+3s, 0)`, each macro round
runs four phases — a register-transfer chain (rule 3), a `d`→`e` drain (rule 4/5), a
coupled `c`/`e` odometer (rules 1/2, split on the parity of `c`), and a `b`-drain
(rules 3/1) — carrying `Cf n s ⊢⁺ Cf (n+1) (n+2+3s)`. Since this macro is total over
all `(n, s)`, the machine never halts, bootstrapping from `c₀` (12 steps) to `Cf 2 0`.

Author: Claude (Opus 4.8)
Tokens used: 160596
-/

namespace Sz23_694_unofficial_256

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Rule 2 (`a≥1, e≥1`) fires whenever `c = 0`, regardless of the symbolic `b`. -/
theorem hR2 (a b d e : ℕ) : fm ⟨a+1,b,0,d,e+1⟩ = some ⟨a,b+2,0,d+1,e⟩ := by
  rcases b with _ | b <;> rfl

/-- Rule 3 (`a≥1`) fires whenever `c = 0` and `e = 0`, regardless of the symbolic `b`. -/
theorem hR3 (a b d : ℕ) : fm ⟨a+1,b,0,d,0⟩ = some ⟨a,b,1,d+1,0⟩ := by
  rcases b with _ | b <;> rfl

/-- Phase A: register-transfer chain via rule 3, draining `a` into `c` and `d`. -/
theorem phaseA_star : ∀ a c d, (⟨a,0,c,d,0⟩:Q) [fm]⊢* ⟨0,0,c+a,d+a,0⟩ := by
  intro a; induction' a with a ih <;> intro c d
  · exists 0
  · step fm
    apply stepStar_trans (ih (c+1) (d+1))
    rw [show c+1+a = c+(a+1) from by ring, show d+1+a = d+(a+1) from by ring]; finish

/-- Phase B: rule-4 chain then rule 5, converting an odd `d` into `e`. -/
theorem phaseB : ∀ k c e, (⟨0,0,c,2*k+1,e⟩:Q) [fm]⊢* ⟨0,1,c,0,e+k⟩ := by
  intro k; induction' k with k ih <;> intro c e
  · step fm; finish
  · rw [show 2*(k+1)+1 = (2*k+1)+2 from by ring]
    step fm
    apply stepStar_trans (ih c (e+1))
    rw [show e+1+k = e+(k+1) from by ring]; finish

/-- Phase C₁: the `(rule 2, rule 1, rule 1)` super-step loop draining `c` by `2` per round. -/
theorem c1loop : ∀ t a C d e, (⟨a+1,0,C+2*t,d,e+t⟩:Q) [fm]⊢* ⟨a+1+3*t,0,C,d+3*t,e⟩ := by
  intro t; induction' t with t ih <;> intro a C d e
  · exists 0
  · rw [show C+2*(t+1) = (C+2*t+1)+1 from by ring, show e+(t+1) = (e+t)+1 from by ring,
      show a+1+3*(t+1) = a+3+1+3*t from by ring, show d+3*(t+1) = d+3+3*t from by ring]
    step fm; step fm; step fm
    apply stepStar_trans _ (ih (a+3) C (d+3) e)
    rw [show a+2+2 = a+3+1 from by ring, show d+1+1+1 = d+3 from by ring]; finish

/-- Phase C₂ / D-style drain: rule 2 repeated while `c = 0`, draining `e`. -/
theorem c2loop : ∀ E a B d, (⟨a+E,B,0,d,E⟩:Q) [fm]⊢* ⟨a,B+2*E,0,d+E,0⟩ := by
  intro E; induction' E with E ih <;> intro a B d
  · finish
  · rw [show a+(E+1) = (a+E)+1 from by ring]
    apply stepStar_trans (step_stepStar (hR2 (a+E) B d E))
    apply stepStar_trans (ih a (B+2) (d+1))
    rw [show B+2+2*E = B+2*(E+1) from by ring, show d+1+E = d+(E+1) from by ring]; finish

/-- Phase D: the `(rule 3, rule 1)` super-step loop draining `b` into `a` and `d`. -/
theorem phaseD : ∀ B a d, (⟨a+1,B,0,d,0⟩:Q) [fm]⊢* ⟨a+1+B,0,0,d+2*B,0⟩ := by
  intro B; induction' B with B ih <;> intro a d
  · finish
  · apply stepStar_trans (step_stepStar (hR3 a (B+1) d))
    step fm
    apply stepStar_trans (ih (a+1) (d+2))
    rw [show a+1+1+B = a+1+(B+1) from by ring, show d+2+2*B = d+2*(B+1) from by ring]; finish

/-- Phase C: the coupled `c`/`e` odometer, dispatched on the parity of `c = n+1+s`. -/
theorem phaseC (n s : ℕ) :
    (⟨2,0,n+1+s,1,n+2+2*s⟩:Q) [fm]⊢* ⟨n+2,n+3+3*s,0,2*n+4+3*s,0⟩ := by
  rcases Nat.even_or_odd' (n+1+s) with ⟨t, ht | ht⟩
  · -- even: n+1+s = 2*t, so C₁ drains c exactly to 0
    have h1 := c1loop t 1 0 1 (n+2+2*s-t)
    rw [show (0:ℕ)+2*t = n+1+s from by omega,
        show (n+2+2*s-t)+t = n+2+2*s from by omega] at h1
    have h2 := c2loop (n+2+2*s-t) (n+2) 0 (1+3*t)
    rw [show (n+2)+(n+2+2*s-t) = 1+1+3*t from by omega,
        show (0:ℕ)+2*(n+2+2*s-t) = n+3+3*s from by omega,
        show (1+3*t)+(n+2+2*s-t) = 2*n+4+3*s from by omega] at h2
    exact stepStar_trans h1 h2
  · -- odd: n+1+s = 2*t+1, so C₁ leaves c = 1, then a short tail before C₂
    have h1 := c1loop t 1 1 1 (n+2+2*s-t)
    rw [show (1:ℕ)+2*t = n+1+s from by omega,
        show (n+2+2*s-t)+t = n+2+2*s from by omega] at h1
    rw [show n+2+2*s-t = (n+2+2*s-t-1)+1 from by omega,
        show (1:ℕ)+1+3*t = (1+3*t)+1 from by ring] at h1
    apply stepStar_trans h1
    step fm; step fm
    have h2 := c2loop (n+2+2*s-t-1) (n+2) 1 (3+3*t)
    rw [show (n+2)+(n+2+2*s-t-1) = 1+3*t+2 from by omega,
        show (1:ℕ)+2*(n+2+2*s-t-1) = n+3+3*s from by omega,
        show (3+3*t)+(n+2+2*s-t-1) = 2*n+4+3*s from by omega,
        show (3:ℕ)+3*t = 1+3*t+1+1 from by ring] at h2
    exact h2

/-- The macro round: `Cf n s ⊢⁺ Cf (n+1) (n+2+3s)`, total over all `(n, s)`. -/
theorem main (n s : ℕ) :
    (⟨n+2+s,0,0,n+3+3*s,0⟩:Q) [fm]⊢⁺ ⟨2*n+5+3*s,0,0,4*n+10+9*s,0⟩ := by
  have hA := phaseA_star (n+2+s) 0 (n+3+3*s)
  rw [show (0:ℕ)+(n+2+s) = n+2+s from by ring,
      show (n+3+3*s)+(n+2+s) = 2*(n+2+2*s)+1 from by ring] at hA
  have hB := phaseB (n+2+2*s) (n+2+s) 0
  rw [show (0:ℕ)+(n+2+2*s) = n+2+2*s from by ring] at hB
  have hAB := stepStar_trans hA hB
  have hR1 : fm ⟨0,1,n+2+s,0,n+2+2*s⟩ = some ⟨2,0,n+1+s,1,n+2+2*s⟩ := by
    rw [show n+2+s = (n+1+s)+1 from by ring]; rfl
  have hC := phaseC n s
  have hD := phaseD (n+3+3*s) (n+1) (2*n+4+3*s)
  rw [show (n+1)+1 = n+2 from by ring,
      show (n+1)+1+(n+3+3*s) = 2*n+5+3*s from by ring,
      show (2*n+4+3*s)+2*(n+3+3*s) = 4*n+10+9*s from by ring] at hD
  have hCD := stepStar_trans hC hD
  exact stepStar_stepPlus_stepPlus hAB
    (stepPlus_stepStar_stepPlus (step_stepPlus hR1) hCD)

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
