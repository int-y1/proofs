import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #607: [9/10, 22/21, 3773/2, 5/11, 4/5]

Vector representation:
```
-1  2 -1  0  0
 1 -1  0 -1  1
-1  0  0  3  1
 0  0  1  0 -1
 2  0 -1  0  0
```

This Fractran program doesn't halt. It is a register relabel of the proven cluster
member #566 (the same macro table on the induced index map), but the two leading
fractions are swapped, which flips rule priority; so while the high-level dynamics and
the non-halting invariant port verbatim, the low-level phase lemmas had to be rederived
for this machine. The reachable orbit passes through canonical states `(0,0,0,d,e)` with
`d,e ≥ 1`. Each round moves the counter `e` into the working register `c` (rule `R4`),
opens with `R5,R1,R1`, then runs interleaved `R2/R1` "pairs" that shift `c` into `d`
while tripling the size register. In the clean regime (`e ≤ d+2`) the round lands with
`e' = 3e-1 ≡ 2 (mod 3)`; in the deep regime (`e > d+2`) the round recycles through a
base-3 odometer on `c` (rule block `R5,R1,R1`) and would halt only when `e ≡ 0 (mod 3)`,
but deep states are only reached right after a clean step, so every deep state the orbit
visits has `e ≡ 2 (mod 3)` and never halts. The invariant `P = (0,0,0,d,e)` with
`d,e ≥ 1` and `(e ≤ d+2 ∨ e ≡ 2 mod 3)` is closed under one round and contains the orbit;
only the 1-step bootstrap `(1,0,0,0,0) ⊢ (0,0,0,3,1)` is needed.

Author: Claude (Opus 4.8)
Tokens used: 172050
-/

namespace Sz23_694_unofficial_607

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Rule `R4` chain: with `b = 0`, moves `e` into `c`. -/
theorem cToCb0 : ∀ e c d, ((0,0,c,d,e):Q) [fm]⊢* (0,0,c+e,d,0) := by
  intro e; induction' e with e ih <;> intro c d
  · simp only [Nat.add_zero]; finish
  · have hstep : ((0,0,c,d,e+1):Q) [fm]⊢ (0,0,c+1,d,e) := by rcases d with _|d <;> rfl
    have h := ih (c+1) d
    rw [show (c+1)+e = c+(e+1) from by ring] at h
    exact stepStar_trans (step_stepStar hstep) h

/-- Rule `R4` chain: with `d = 0`, moves `e` into `c` (works for any `b`). -/
theorem cToCd0 : ∀ e B c, ((0,B,c,0,e):Q) [fm]⊢* (0,B,c+e,0,0) := by
  intro e; induction' e with e ih <;> intro B c
  · simp only [Nat.add_zero]; finish
  · have hstep : ((0,B,c,0,e+1):Q) [fm]⊢ (0,B,c+1,0,e) := by rcases B with _|B <;> rfl
    have h := ih B (c+1)
    rw [show (c+1)+e = c+(e+1) from by ring] at h
    exact stepStar_trans (step_stepStar hstep) h

/-- Opening `R5,R1,R1` block. -/
theorem OPEN : ∀ c d, ((0,0,c+3,d,0):Q) [fm]⊢* (0,4,c,d,0) := by
  intro c d
  have hR5 : ((0,0,c+3,d,0):Q) [fm]⊢ (2,0,c+2,d,0) := by rcases d with _|d <;> rfl
  have hR1a : ((2,0,c+2,d,0):Q) [fm]⊢ (1,2,c+1,d,0) := by rfl
  have hR1b : ((1,2,c+1,d,0):Q) [fm]⊢ (0,4,c,d,0) := by rfl
  exact stepStar_trans (step_stepStar hR5)
    (stepStar_trans (step_stepStar hR1a) (step_stepStar hR1b))

/-- `R5,R1` block used by the base-3 odometer to finish the last digit. -/
theorem base2 : ∀ B, ((0,B,2,0,0):Q) [fm]⊢* (1,B+2,0,0,0) := by
  intro B
  have hR5 : ((0,B,2,0,0):Q) [fm]⊢ (2,B,1,0,0) := by rcases B with _|B <;> rfl
  have hR1 : ((2,B,1,0,0):Q) [fm]⊢ (1,B+2,0,0,0) := by rfl
  exact stepStar_trans (step_stepStar hR5) (step_stepStar hR1)

/-- Interleaved `R2,R1` pairs: shift `k` from `c` into `d` (and count into `b`,`e`). -/
theorem PAIRS : ∀ k b c d e, ((0,b+1,c+k,d+k,e):Q) [fm]⊢* (0,b+1+k,c,d,e+k) := by
  intro k; induction' k with k ih <;> intro b c d e
  · simp only [Nat.add_zero]; finish
  · rw [show c+(k+1) = (c+k)+1 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    have hR2 : ((0,b+1,(c+k)+1,(d+k)+1,e):Q) [fm]⊢ (1,b,(c+k)+1,d+k,e+1) := by rfl
    have hR1 : ((1,b,(c+k)+1,d+k,e+1):Q) [fm]⊢ (0,b+2,c+k,d+k,e+1) := by rfl
    have h := ih (b+1) c d (e+1)
    rw [show (b+1)+1+k = b+1+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring] at h
    exact stepStar_trans (step_stepStar hR2) (stepStar_trans (step_stepStar hR1) h)

/-- Base-3 odometer on `c`: `R5,R1,R1` block repeated `q` times, `b += 4` each. -/
theorem baseCq : ∀ q B c, ((0,B,c+3*q,0,0):Q) [fm]⊢* (0,B+4*q,c,0,0) := by
  intro q; induction' q with q ih <;> intro B c
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show c+3*(q+1) = (c+3*q)+3 from by ring]
    have hR5 : ((0,B,(c+3*q)+3,0,0):Q) [fm]⊢ (2,B,(c+3*q)+2,0,0) := by rcases B with _|B <;> rfl
    have hR1a : ((2,B,(c+3*q)+2,0,0):Q) [fm]⊢ (1,B+2,(c+3*q)+1,0,0) := by rfl
    have hR1b : ((1,B+2,(c+3*q)+1,0,0):Q) [fm]⊢ (0,B+4,c+3*q,0,0) := by rfl
    have h := ih (B+4) c
    rw [show (B+4)+4*q = B+4*(q+1) from by ring] at h
    exact stepStar_trans (step_stepStar hR5)
      (stepStar_trans (step_stepStar hR1a) (stepStar_trans (step_stepStar hR1b) h))

/-- Rule `R3` chain: drain `a` into `d,e`. -/
theorem R3chain : ∀ a d e, ((a,0,0,d,e):Q) [fm]⊢* (0,0,0,d+3*a,e+a) := by
  intro a; induction' a with a ih <;> intro d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have hR3 : ((a+1,0,0,d,e):Q) [fm]⊢ (a,0,0,d+3,e+1) := by
      rcases d with _|d <;> rcases e with _|e <;> rfl
    have h := ih (d+3) (e+1)
    rw [show (d+3)+3*a = d+3*(a+1) from by ring, show (e+1)+a = e+(a+1) from by ring] at h
    exact stepStar_trans (step_stepStar hR3) h

/-- Combined `R2/R3` drain: fully drains `a,b` into `d,e`. -/
theorem DRAIN : ∀ N a b d e, 5*a+5*b+d ≤ N → (b = 0 ∨ 1 ≤ a+d) →
    ((a,b,0,d,e):Q) [fm]⊢* (0,0,0,d+3*a+2*b,e+a+2*b) := by
  intro N; induction' N with N ih
  · intro a b d e hN _
    obtain ⟨rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ d=0 := by omega
    simp only [Nat.mul_zero, Nat.add_zero]; finish
  · intro a b d e hN hH
    rcases b with _|b
    · have h := R3chain a d e
      rw [show d+3*a+2*0 = d+3*a from by ring, show e+a+2*0 = e+a from by ring]
      exact h
    · rcases d with _|d
      · have ha : 1 ≤ a := by rcases hH with h|h <;> omega
        obtain ⟨a,rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
        have hR3 : ((a+1,b+1,0,0,e):Q) [fm]⊢ (a,b+1,0,3,e+1) := by rfl
        have h := ih a (b+1) 3 (e+1) (by omega) (by omega)
        rw [show (3:ℕ)+3*a+2*(b+1) = 0+3*(a+1)+2*(b+1) from by ring,
            show (e+1)+a+2*(b+1) = e+(a+1)+2*(b+1) from by ring] at h
        exact stepStar_trans (step_stepStar hR3) h
      · have hR2 : ((a,b+1,0,d+1,e):Q) [fm]⊢ (a+1,b,0,d,e+1) := by
          rcases a with _|a <;> rfl
        have h := ih (a+1) b d (e+1) (by omega) (by omega)
        rw [show d+3*(a+1)+2*b = (d+1)+3*a+2*(b+1) from by ring,
            show (e+1)+(a+1)+2*b = e+a+2*(b+1) from by ring] at h
        exact stepStar_trans (step_stepStar hR2) h

/-! ## Canonical → canonical macros -/

/-- Shallow round, `e = 1`. -/
theorem macroSh1 : ∀ d, ((0,0,0,d,1):Q) [fm]⊢⁺ (0,0,0,d+6,2) := by
  intro d
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,0,d,1):Q) [fm]⊢* (0,0,1,d,0) := by
    have := cToCb0 1 0 d; simpa using this
  have h2 : ((0,0,1,d,0):Q) [fm]⊢ (2,0,0,d,0) := by rcases d with _|d <;> rfl
  have h3 : ((2,0,0,d,0):Q) [fm]⊢* (0,0,0,d+6,2) := by
    have h := DRAIN (5*2+d) 2 0 d 0 (by omega) (by omega)
    rw [show d+3*2+2*0 = d+6 from by ring, show (0:ℕ)+2+2*0 = 2 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans (step_stepStar h2) h3)

/-- Shallow round, `e = 2`. -/
theorem macroSh2 : ∀ d, ((0,0,0,d,2):Q) [fm]⊢⁺ (0,0,0,d+7,5) := by
  intro d
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,0,d,2):Q) [fm]⊢* (0,0,2,d,0) := by
    have := cToCb0 2 0 d; simpa using this
  have h2 : ((0,0,2,d,0):Q) [fm]⊢ (2,0,1,d,0) := by rcases d with _|d <;> rfl
  have h3 : ((2,0,1,d,0):Q) [fm]⊢ (1,2,0,d,0) := by rfl
  have h4 : ((1,2,0,d,0):Q) [fm]⊢* (0,0,0,d+7,5) := by
    have h := DRAIN (5*1+5*2+d) 1 2 d 0 (by omega) (by omega)
    rw [show d+3*1+2*2 = d+7 from by ring, show (0:ℕ)+1+2*2 = 5 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans (step_stepStar h2)
    (stepStar_trans (step_stepStar h3) h4))

/-- Shallow round, `e = f+3 ≤ d+2` (`d = f+1+g`). -/
theorem macroSh3 : ∀ f g, ((0,0,0,f+1+g,f+3):Q) [fm]⊢⁺ (0,0,0,2*f+g+9,3*f+8) := by
  intro f g
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,0,f+1+g,f+3):Q) [fm]⊢* (0,0,f+3,f+1+g,0) := by
    have := cToCb0 (f+3) 0 (f+1+g); simpa using this
  have h2 : ((0,0,f+3,f+1+g,0):Q) [fm]⊢* (0,4,f,f+1+g,0) := OPEN f (f+1+g)
  have h3 : ((0,4,f,f+1+g,0):Q) [fm]⊢* (0,4+f,0,g+1,f) := by
    have h := PAIRS f 3 0 (g+1) 0
    rw [show (3:ℕ)+1 = 4 from rfl, show (0:ℕ)+f = f from by ring,
        show (g+1)+f = f+1+g from by ring] at h
    exact h
  have h4 : ((0,4+f,0,g+1,f):Q) [fm]⊢* (0,0,0,2*f+g+9,3*f+8) := by
    have h := DRAIN (5*(4+f)+(g+1)) 0 (4+f) (g+1) f (by omega) (by omega)
    rw [show (g+1)+3*0+2*(4+f) = 2*f+g+9 from by ring,
        show f+0+2*(4+f) = 3*f+8 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))

/-- Deep round, `e = 3M+5 > d+2`. -/
theorem macroDeep : ∀ d M, d ≤ 3*M+2 →
    ((0,0,0,d,3*M+5):Q) [fm]⊢⁺ (0,0,0,2*d+8*M+15,2*d+8*M+13) := by
  intro d M hd
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  obtain ⟨s, hs⟩ : ∃ s, 3*M+2 = d + s := ⟨3*M+2-d, by omega⟩
  have h1 : ((0,0,0,d,3*M+5):Q) [fm]⊢* (0,0,3*M+5,d,0) := by
    have := cToCb0 (3*M+5) 0 d; simpa using this
  have h2 : ((0,0,3*M+5,d,0):Q) [fm]⊢* (0,4,3*M+2,d,0) := by
    have h := OPEN (3*M+2) d
    rw [show (3*M+2)+3 = 3*M+5 from by ring] at h
    exact h
  have h3 : ((0,4,3*M+2,d,0):Q) [fm]⊢* (0,4+d,s,0,d) := by
    have h := PAIRS d 3 s 0 0
    rw [show (3:ℕ)+1 = 4 from rfl, show s+d = 3*M+2 from by omega,
        show (0:ℕ)+d = d from by ring] at h
    exact h
  have h4 : ((0,4+d,s,0,d):Q) [fm]⊢* (0,4+d,3*M+2,0,0) := by
    have h := cToCd0 d (4+d) s
    rw [show s+d = 3*M+2 from by omega] at h
    exact h
  have h5 : ((0,4+d,3*M+2,0,0):Q) [fm]⊢* (0,4+d+4*M,2,0,0) := by
    have h := baseCq M (4+d) 2
    rw [show (2:ℕ)+3*M = 3*M+2 from by ring, show (4+d)+4*M = 4+d+4*M from by ring] at h
    exact h
  have h6 : ((0,4+d+4*M,2,0,0):Q) [fm]⊢* (1,6+d+4*M,0,0,0) := by
    have h := base2 (4+d+4*M)
    rw [show (4+d+4*M)+2 = 6+d+4*M from by ring] at h
    exact h
  have h7 : ((1,6+d+4*M,0,0,0):Q) [fm]⊢* (0,0,0,2*d+8*M+15,2*d+8*M+13) := by
    have h := DRAIN (5*1+5*(6+d+4*M)+0) 1 (6+d+4*M) 0 0 (by omega) (by omega)
    rw [show (0:ℕ)+3*1+2*(6+d+4*M) = 2*d+8*M+15 from by ring,
        show (0:ℕ)+1+2*(6+d+4*M) = 2*d+8*M+13 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 (stepStar_trans h6 h7)))))

/-! ## Invariant and main theorem -/

def P (q : Q) : Prop :=
  ∃ d e, q = ((0,0,0,d,e):Q) ∧ 1 ≤ d ∧ 1 ≤ e ∧ (e ≤ d+2 ∨ e % 3 = 2)

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨d, e, rfl, hd, he, hP⟩ := hq
  by_cases hsh : e ≤ d+2
  · rcases e with _ | e
    · omega
    · rcases e with _ | e
      · exact ⟨_, ⟨d+6, 2, rfl, by omega, by omega, by omega⟩, macroSh1 d⟩
      · rcases e with _ | e
        · exact ⟨_, ⟨d+7, 5, rfl, by omega, by omega, by omega⟩, macroSh2 d⟩
        · obtain ⟨g, rfl⟩ : ∃ g, d = e+1+g := ⟨d-(e+1), by omega⟩
          exact ⟨_, ⟨2*e+g+9, 3*e+8, rfl, by omega, by omega, by omega⟩, macroSh3 e g⟩
  · have hmod : e % 3 = 2 := by rcases hP with h | h <;> omega
    obtain ⟨M, rfl⟩ : ∃ M, e = 3*M+5 := ⟨(e-5)/3, by omega⟩
    exact ⟨_, ⟨2*d+8*M+15, 2*d+8*M+13, rfl, by omega, by omega, by omega⟩,
      macroDeep d M (by omega)⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,0,3,1)) (by execute fm 1)
  exact progress_nonhalt P progress ⟨3, 1, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_607
