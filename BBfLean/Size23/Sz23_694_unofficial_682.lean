import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #682: [9/70, 44/5, 25/21, 7/11, 35/2]

Vector representation:
```
-1  2 -1 -1  0
 2  0 -1  0  1
 0 -1  2 -1  0
 0  0  0  1 -1
-1  0  1  1  0
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit passes through the canonical b=0 family `(a,0,0,0,e)`. Tracked
there alone the induced index map is Collatz-like (irregular, with occasional
exponential jumps). Widening to the *excursion-output* cross-section — the b=0 states
with `e ≡ 2 (mod 3)`, `a ≡ 2 (mod 6)` and `a ≥ 2e` — turns it into a clean
2-parameter affine odometer: writing such a state as `a = 6β+6γ+8`, `e = 3β+2`, one
full macro-cycle is the deterministic map `(β,γ) ↦ (9β+2γ+12, 9β+2γ+11)`. The
parameterization *is* the invariant (it bakes in the residues and the `a ≥ 2e` bound),
so the family is closed with no residual side condition and `progress_nonhalt_simple`
finishes.

Each macro-cycle is `clean2 · clean1 · exc`, three b=0→b=0 sub-macros dispatched by
`e mod 3`. Every sub-macro decomposes into: `edrain` (R4, move `e` into `d`), `primeB`
(R5,R1 seeding `b`), the interleaved R3/R1/R1 `dsuper` d-drain, a residue tail, and the
R4/R3/R2/R2 `phaseE` drain of `b`. The excursion additionally runs `zdrain`, an R5/R1
drain of `a` down to 1 followed by a fixed R5/R2/R3/R2/R2 recovery, which fires exactly
when the d-drain empties `e` (only possible when `a` is odd — guaranteed by the
parameterization); this is why the machine survives forever instead of reaching one of
the dead states `(0,b,0,0,0)`.

Author: Claude
Tokens used: 205118
-/

namespace Sz23_694_unofficial_682

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | _ => none


theorem sR1 (a b c d e : ℕ) : (⟨a+1,b,c+1,d+1,e⟩:Q) [fm]⊢ ⟨a,b+2,c,d,e⟩ := rfl
theorem sR2a0 (b c d e : ℕ) : (⟨0,b,c+1,d,e⟩:Q) [fm]⊢ ⟨2,b,c,d,e+1⟩ := rfl
theorem sR2d0 (a b c e : ℕ) : (⟨a,b,c+1,0,e⟩:Q) [fm]⊢ ⟨a+2,b,c,0,e+1⟩ := by rcases a with _|a <;> rfl
theorem sR3c0 (a b d e : ℕ) : (⟨a,b+1,0,d+1,e⟩:Q) [fm]⊢ ⟨a,b,2,d,e⟩ := by rcases a with _|a <;> rfl
theorem sR4' (a b e : ℕ) : (⟨a,b,0,0,e+1⟩:Q) [fm]⊢ ⟨a,b,0,1,e⟩ := by
  rcases a with _|a <;> rcases b with _|b <;> rfl
theorem sR4d (a d e : ℕ) : (⟨a,0,0,d,e+1⟩:Q) [fm]⊢ ⟨a,0,0,d+1,e⟩ := by
  rcases a with _|a <;> rcases d with _|d <;> rfl
theorem sR5d0 (a b : ℕ) : (⟨a+1,b,0,0,0⟩:Q) [fm]⊢ ⟨a,b,1,1,0⟩ := by rcases b with _|b <;> rfl
theorem sR5b0 (a d : ℕ) : (⟨a+1,0,0,d,0⟩:Q) [fm]⊢ ⟨a,0,1,d+1,0⟩ := by rcases d with _|d <;> rfl

/-- L1: move `e` into `d` (R4 repeated). -/
theorem edrain : ∀ e a d, (⟨a,0,0,d,e⟩:Q) [fm]⊢* ⟨a,0,0,d+e,0⟩ := by
  intro e; induction e with
  | zero => intro a d; rw [show d+0=d from by ring]; finish
  | succ e ih =>
    intro a d
    apply stepStar_trans (step_stepStar (sR4d a d e))
    rw [show d+(e+1)=(d+1)+e from by ring]
    exact ih a (d+1)

/-- L3: prime `b` from 0 to 2 (R5 then R1), keeping `d`. -/
theorem primeB (a d : ℕ) : (⟨a+2,0,0,d,0⟩:Q) [fm]⊢⁺ ⟨a,2,0,d,0⟩ := by
  apply step_stepStar_stepPlus (sR5b0 (a+1) d)
  exact step_stepStar (sR1 a 0 0 d 0)

/-- L2: the d-drain super-round, `k` times: consume `3k` of `d`, `2k` of `a`,
produce `3k` of `b`. -/
theorem dsuper : ∀ k a b d, (⟨a+2*k, b+1, 0, d+3*k, 0⟩:Q) [fm]⊢* ⟨a, b+1+3*k, 0, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a b d; rw [show a+2*0=a from by ring, show d+3*0=d from by ring,
      show b+1+3*0=b+1 from by ring]; finish
  | succ k ih =>
    intro a b d
    rw [show a+2*(k+1) = (a+2*k)+2 from by ring, show d+3*(k+1)=(d+3*k)+3 from by ring]
    apply stepStar_trans (step_stepStar (sR3c0 ((a+2*k)+2) b ((d+3*k)+2) 0))
    apply stepStar_trans (step_stepStar (sR1 ((a+2*k)+1) b 1 ((d+3*k)+1) 0))
    apply stepStar_trans (step_stepStar (sR1 (a+2*k) (b+2) 0 (d+3*k) 0))
    rw [show b+1+3*(k+1) = (b+3)+1+3*k from by ring]
    exact ih a (b+3) d

/-- L5: phase E, drain `b`: each unit fires R4,R3,R2,R2 giving `a+=4, b-=1, e+=1`. -/
theorem phaseE : ∀ B a e, (⟨a,B,0,0,e+1⟩:Q) [fm]⊢* ⟨a+4*B,0,0,0,e+1+B⟩ := by
  intro B; induction B with
  | zero => intro a e; rw [show a+4*0=a from by ring, show e+1+0=e+1 from by ring]; finish
  | succ B ih =>
    intro a e
    apply stepStar_trans (step_stepStar (sR4' a (B+1) e))
    apply stepStar_trans (step_stepStar (sR3c0 a B 0 e))
    apply stepStar_trans (step_stepStar (sR2d0 a B 1 e))
    apply stepStar_trans (step_stepStar (sR2d0 (a+2) B 0 (e+1)))
    rw [show a+4*(B+1)=(a+4)+4*B from by ring, show e+1+(B+1)=(e+1)+1+B from by ring]
    exact ih (a+4) (e+1)

/-- Macro for a b=0 state with `E = 3q+2` (clean, `E ≡ 2 mod 3`). -/
theorem macro_clean2 (q s : ℕ) :
    (⟨2*q+3+s, 0,0,0, 3*q+2⟩:Q) [fm]⊢⁺ ⟨s+12*q+14, 0,0,0, 3*q+4⟩ := by
  apply stepStar_stepPlus_stepPlus (edrain (3*q+2) (2*q+3+s) 0)
  rw [show (0:ℕ)+(3*q+2) = 3*q+2 from by ring, show 2*q+3+s = (2*q+1+s)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (primeB (2*q+1+s) (3*q+2))
  rw [show (2*q+1+s : ℕ) = (s+1)+2*q from by ring, show (3*q+2:ℕ) = 2+3*q from by ring]
  apply stepStar_trans (dsuper q (s+1) 1 2)
  rw [show (1+1+3*q:ℕ) = (3*q+1)+1 from by ring]
  -- state ⟨s+1, (3*q+1)+1, 0, 2, 0⟩
  apply stepStar_trans (step_stepStar (sR3c0 (s+1) (3*q+1) 1 0))
  -- state ⟨s+1, 3*q+1, 2, 1, 0⟩
  apply stepStar_trans (step_stepStar (sR1 s (3*q+1) 1 0 0))
  -- state ⟨s, (3*q+1)+2, 1, 0, 0⟩
  rw [show (3*q+1)+2 = 3*q+3 from by ring]
  apply stepStar_trans (step_stepStar (sR2d0 s (3*q+3) 0 0))
  -- state ⟨s+2, 3*q+3, 0, 0, 1⟩
  apply stepStar_trans (phaseE (3*q+3) (s+2) 0)
  rw [show (s+2)+4*(3*q+3) = s+12*q+14 from by ring, show (0:ℕ)+1+(3*q+3) = 3*q+4 from by ring]
  finish

/-- Macro for a b=0 state with `E = 3q+1` (clean, `E ≡ 1 mod 3`). -/
theorem macro_clean1 (q s : ℕ) :
    (⟨2*q+3+s, 0,0,0, 3*q+1⟩:Q) [fm]⊢⁺ ⟨s+12*q+9, 0,0,0, 3*q+3⟩ := by
  apply stepStar_stepPlus_stepPlus (edrain (3*q+1) (2*q+3+s) 0)
  rw [show (0:ℕ)+(3*q+1) = 3*q+1 from by ring, show 2*q+3+s = (2*q+1+s)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (primeB (2*q+1+s) (3*q+1))
  rw [show (2*q+1+s : ℕ) = (s+1)+2*q from by ring, show (3*q+1:ℕ) = 1+3*q from by ring]
  apply stepStar_trans (dsuper q (s+1) 1 1)
  rw [show (1+1+3*q:ℕ) = (3*q+1)+1 from by ring]
  apply stepStar_trans (step_stepStar (sR3c0 (s+1) (3*q+1) 0 0))
  apply stepStar_trans (step_stepStar (sR2d0 (s+1) (3*q+1) 1 0))
  apply stepStar_trans (step_stepStar (sR2d0 (s+3) (3*q+1) 0 1))
  apply stepStar_trans (phaseE (3*q+1) (s+5) 1)
  rw [show (s+5)+4*(3*q+1) = s+12*q+9 from by ring, show 1+1+(3*q+1) = 3*q+3 from by ring]
  finish

/-- Full d-drain: `k` super-rounds reducing `d = 3k` to `0`. -/
theorem dsuperFull (k a b : ℕ) : (⟨a+2*k, b+1, 0, 3*k, 0⟩:Q) [fm]⊢* ⟨a, b+1+3*k, 0, 0, 0⟩ := by
  nth_rewrite 1 [show (3*k:ℕ)=0+3*k from by ring]
  exact dsuper k a b 0

/-- Phase Z auxiliary: drain `2m` from `a`, doubling into `b`. -/
theorem zdrainAux : ∀ m a B, (⟨a+2*m, B, 0,0,0⟩:Q) [fm]⊢* ⟨a, B+2*m, 0,0,0⟩ := by
  intro m; induction m with
  | zero => intro a B; rw [show a+2*0=a from by ring, show B+2*0=B from by ring]; finish
  | succ m ih =>
    intro a B
    rw [show a+2*(m+1)=(a+2*m)+2 from by ring]
    apply stepStar_trans (step_stepStar (sR5d0 ((a+2*m)+1) B))
    apply stepStar_trans (step_stepStar (sR1 (a+2*m) B 0 0 0))
    rw [show B+2*(m+1)=(B+2)+2*m from by ring]
    exact ih a (B+2)

/-- Phase Z tail: from `a = 1` recover to `(6, ·, 0, 0, 3)`. -/
theorem ztail (B : ℕ) : (⟨1, B+1, 0,0,0⟩:Q) [fm]⊢* ⟨6, B, 0,0,3⟩ := by
  apply stepStar_trans (step_stepStar (sR5d0 0 (B+1)))
  apply stepStar_trans (step_stepStar (sR2a0 (B+1) 0 1 0))
  apply stepStar_trans (step_stepStar (sR3c0 2 B 0 1))
  apply stepStar_trans (step_stepStar (sR2d0 2 B 1 1))
  apply stepStar_trans (step_stepStar (sR2d0 4 B 0 2))
  finish

/-- Phase Z: from an odd `a = 2m+1` (with `b ≥ 1`) recover to `(6, b-1+2m, 0, 0, 3)`. -/
theorem zdrain (m B : ℕ) : (⟨2*m+1, B+1, 0,0,0⟩:Q) [fm]⊢* ⟨6, B+2*m, 0,0,3⟩ := by
  rw [show 2*m+1=1+2*m from by ring]
  apply stepStar_trans (zdrainAux m 1 (B+1))
  rw [show (B+1)+2*m = (B+2*m)+1 from by ring]
  exact ztail (B+2*m)

/-- Macro for a b=0 state with `E = 3q` and `a` odd (excursion, `E ≡ 0 mod 3`). -/
theorem macro_exc (q s : ℕ) :
    (⟨2*q+3+2*s, 0,0,0, 3*q⟩:Q) [fm]⊢⁺ ⟨12*q+8*s+10, 0,0,0, 3*q+2*s+4⟩ := by
  apply stepStar_stepPlus_stepPlus (edrain (3*q) (2*q+3+2*s) 0)
  rw [show (0:ℕ)+3*q = 3*q from by ring, show 2*q+3+2*s = (2*q+1+2*s)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (primeB (2*q+1+2*s) (3*q))
  rw [show (2*q+1+2*s : ℕ) = (2*s+1)+2*q from by ring]
  apply stepStar_trans (dsuperFull q (2*s+1) 1)
  rw [show (1+1+3*q:ℕ) = (3*q+1)+1 from by ring]
  apply stepStar_trans (zdrain s (3*q+1))
  rw [show (3*q+1)+2*s = 3*q+2*s+1 from by ring]
  apply stepStar_trans (phaseE (3*q+2*s+1) 6 2)
  rw [show 6+4*(3*q+2*s+1) = 12*q+8*s+10 from by ring]
  rw [show 2+1+(3*q+2*s+1) = 3*q+2*s+4 from by ring]
  finish

/-- Super-macro: one full `clean2, clean1, exc` cycle between excursion-output states. -/
theorem superMacro (β γ : ℕ) :
    (⟨6*β+6*γ+8, 0,0,0, 3*β+2⟩:Q) [fm]⊢⁺
      ⟨6*(9*β+2*γ+12)+6*(9*β+2*γ+11)+8, 0,0,0, 3*(9*β+2*γ+12)+2⟩ := by
  have h1 : (⟨6*β+6*γ+8, 0,0,0, 3*β+2⟩:Q) [fm]⊢⁺ ⟨16*β+6*γ+19, 0,0,0, 3*β+4⟩ := by
    have h := macro_clean2 β (4*β+6*γ+5)
    rw [show (2*β+3+(4*β+6*γ+5):ℕ)=6*β+6*γ+8 from by ring,
        show ((4*β+6*γ+5)+12*β+14:ℕ)=16*β+6*γ+19 from by ring] at h
    exact h
  have h2 : (⟨16*β+6*γ+19, 0,0,0, 3*β+4⟩:Q) [fm]⊢⁺ ⟨26*β+6*γ+35, 0,0,0, 3*β+6⟩ := by
    have h := macro_clean1 (β+1) (14*β+6*γ+14)
    rw [show (2*(β+1)+3+(14*β+6*γ+14):ℕ)=16*β+6*γ+19 from by ring,
        show (3*(β+1)+1:ℕ)=3*β+4 from by ring,
        show ((14*β+6*γ+14)+12*(β+1)+9:ℕ)=26*β+6*γ+35 from by ring,
        show (3*(β+1)+3:ℕ)=3*β+6 from by ring] at h
    exact h
  have h3 : (⟨26*β+6*γ+35, 0,0,0, 3*β+6⟩:Q) [fm]⊢⁺
      ⟨6*(9*β+2*γ+12)+6*(9*β+2*γ+11)+8, 0,0,0, 3*(9*β+2*γ+12)+2⟩ := by
    have h := macro_exc (β+2) (12*β+3*γ+14)
    rw [show (2*(β+2)+3+2*(12*β+3*γ+14):ℕ)=26*β+6*γ+35 from by ring,
        show (3*(β+2):ℕ)=3*β+6 from by ring,
        show (12*(β+2)+8*(12*β+3*γ+14)+10:ℕ)=6*(9*β+2*γ+12)+6*(9*β+2*γ+11)+8 from by ring,
        show (3*β+6+2*(12*β+3*γ+14)+4:ℕ)=3*(9*β+2*γ+12)+2 from by ring] at h
    exact h
  exact stepPlus_trans h1 (stepPlus_trans h2 h3)

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨122,0,0,0,32⟩:Q)) ?_
  · apply progress_nonhalt_simple
      (C := fun i : ℕ×ℕ => (⟨6*i.1+6*i.2+8, 0,0,0, 3*i.1+2⟩:Q)) (10,9)
    intro i
    exact ⟨(9*i.1+2*i.2+12, 9*i.1+2*i.2+11), superMacro i.1 i.2⟩
  · apply stepStar_trans (c₂ := (⟨29,0,0,0,6⟩:Q)) (by execute fm 48)
    exact stepPlus_stepStar (macro_exc 2 11)

end Sz23_694_unofficial_682
