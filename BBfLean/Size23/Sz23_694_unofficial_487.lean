import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #487: [7/15, 3/14, 16/33, 55/2, 6/5]

Vector representation:
```
 0 -1 -1  1  0
-1  1  0 -1  0
 4 -1  0  0 -1
-1  0  1  0  1
 1  1 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the orbit is recurrent on the canonical family
`(a,0,0,0,e)` with `a` coprime to `6` (`a ≡ 1` or `5 (mod 6)`), starting from
`a = 5, e = 0`. This machine is the sibling of #486 with the `e`-increment moved
from `R5` to `R4`; consequently `e` no longer returns to `0` but grows by `4m+3`
(resp. `4m+4`) each canonical step, while the register `e` merely rides along
untouched through the whole drain. Each canonical state first `R4`-drains `a` into
`c` (adding `a` to `e`), giving `(0,0,a,0,e+a)`. A four-rule "block" (`R5,R1,R2,R1`)
then repeats, mapping `(0,0,c+3,d,e)` to `(0,0,c,d+1,e)`, converting `a = 3q+r` into
`(0,0,r,q,e')`. A short opening (`R5,R1,R2,R3` for `r=2`; `R5,R2` for `r=1`) enters
an interleaved `R2`/`R3` drain with `c = 0`: while `d ≥ 1` and `a ≥ 1`, `R2` moves
`d` into `b`; when `a` runs out, `R3` refills `a` by `4` while draining `b`/`e`;
when `d` hits `0` the remaining `b` drains by `R3`. The exact number of `R3` firings
is `b+d`, so the drain lands cleanly on the next canonical `(a',0,0,0,e-(b+d))` with
`a' = a+2` when `a ≡ 5 (mod 6)` and `a' = a+4` when `a ≡ 1 (mod 6)`. Thus `a` runs
through `5,7,11,13,17,19,…` forever (and `e` grows without bound), so the machine
never halts.

Author: Claude
Tokens used: 124673
-/

namespace Sz23_694_unofficial_487

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-- Canonical family indexed by residue flag and counter, carrying the growing `e`. -/
def C : Bool × ℕ × ℕ → Q
  | (false, m, e) => ⟨6*m+5, 0, 0, 0, e⟩
  | (true, m, e) => ⟨6*m+7, 0, 0, 0, e⟩

/-! ## Robust single-step lemmas (handle symbolic registers) -/

theorem sR4 (n a e : ℕ) : (⟨n+1, 0, a, 0, e⟩ : Q) [fm]⊢ ⟨n, 0, a+1, 0, e+1⟩ := by
  cases a <;> rfl

theorem sR2 (a b d e : ℕ) : (⟨a+1, b, 0, d+1, e⟩ : Q) [fm]⊢ ⟨a, b+1, 0, d, e⟩ := by
  cases b <;> rfl

theorem sR3a0 (b d e : ℕ) : (⟨0, b+1, 0, d, e+1⟩ : Q) [fm]⊢ ⟨4, b, 0, d, e⟩ := by
  cases d <;> rfl

theorem sR3d0 (a b e : ℕ) : (⟨a, b+1, 0, 0, e+1⟩ : Q) [fm]⊢ ⟨a+4, b, 0, 0, e⟩ := by
  cases a <;> rfl

/-! ## Phase lemmas -/

/-- `R4` chain: drain `a` into `c`, incrementing `e` each step. -/
theorem transfer_c : ∀ n a e, (⟨n, 0, a, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, a+n, 0, e+n⟩ := by
  intro n; induction' n with n ih <;> intro a e
  · finish
  · apply stepStar_trans (step_stepStar (sR4 n a e))
    rw [show a+(n+1) = (a+1)+n from by ring, show e+(n+1) = (e+1)+n from by ring]
    exact ih (a+1) (e+1)

/-- Block chain (`R5,R1,R2,R1` repeated): `(0,0,3q+c,d,e) ⊢* (0,0,c,d+q,e)`. -/
theorem blockChain : ∀ q c d e, (⟨0, 0, 3*q+c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d+q, e⟩ := by
  intro q; induction' q with q ih <;> intro c d e
  · rw [show 3*0+c = c from by ring]; finish
  · rw [show 3*(q+1)+c = (3*q+c)+3 from by ring]
    step fm; step fm; step fm; step fm
    rw [show d+(q+1) = (d+1)+q from by ring]
    exact ih c (d+1) e

/-- `r=2` opening (`R5,R1,R2,R3`): `(0,0,2,d,E+1) ⊢* (4,0,0,d,E)`. -/
theorem tailR2 : ∀ d E, (⟨0, 0, 2, d, E+1⟩ : Q) [fm]⊢* ⟨4, 0, 0, d, E⟩ := by
  intro d E
  step fm; step fm; step fm; step fm; finish

/-- `r=1` opening (`R5,R2`): `(0,0,1,d+1,E) ⊢* (0,2,0,d,E)`. -/
theorem tailR1 : ∀ d E, (⟨0, 0, 1, d+1, E⟩ : Q) [fm]⊢* ⟨0, 2, 0, d, E⟩ := by
  intro d E
  step fm; step fm; finish

/-- Interleaved `R2`/`R3` drain: `(a,b,0,d,e) ⊢* (a+4b+3d,0,0,0,f)` when `e = f+b+d`. -/
theorem drain : ∀ N, ∀ a b d e f, b + 2*d = N → e = f + b + d → (d = 0 ∨ 1 ≤ a + b) →
    (⟨a, b, 0, d, e⟩ : Q) [fm]⊢* ⟨a + 4*b + 3*d, 0, 0, 0, f⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b d e f hN he hH
  rcases d with _ | d'
  · rcases b with _ | b'
    · have he0 : e = f := by omega
      subst he0
      rw [show a + 4*0 + 3*0 = a from by ring]
      finish
    · have hee : e = (f+b') + 1 := by omega
      subst hee
      apply stepStar_trans (step_stepStar (sR3d0 a b' (f+b')))
      rw [show a + 4*(b'+1) + 3*0 = (a+4) + 4*b' + 3*0 from by ring]
      exact ih b' (by omega) (a+4) b' 0 (f+b') f (by ring) (by omega) (Or.inl rfl)
  · rcases a with _ | a'
    · rcases b with _ | b''
      · rcases hH with h | h <;> omega
      · have hee : e = (f + b'' + (d'+1)) + 1 := by omega
        subst hee
        apply stepStar_trans (step_stepStar (sR3a0 b'' (d'+1) (f+b''+(d'+1))))
        rw [show (0:ℕ) + 4*(b''+1) + 3*(d'+1) = 4 + 4*b'' + 3*(d'+1) from by ring]
        exact ih (b'' + 2*(d'+1)) (by omega) 4 b'' (d'+1) (f+b''+(d'+1)) f
          (by ring) (by omega) (Or.inr (by omega))
    · apply stepStar_trans (step_stepStar (sR2 a' b d' e))
      rw [show (a'+1) + 4*b + 3*(d'+1) = a' + 4*(b+1) + 3*d' from by ring]
      exact ih ((b+1) + 2*d') (by omega) a' (b+1) d' e f (by ring) (by omega) (Or.inr (by omega))

/-! ## Canonical macros -/

/-- `(6m+5,0,0,0,e) ⊢* (6m+7,0,0,0,e+4m+3)` (`a ≡ 5 (mod 6)`, `a += 2`). -/
theorem macro_false_star (m e : ℕ) :
    (⟨6*m+5, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨6*m+7, 0, 0, 0, e+4*m+3⟩ := by
  apply stepStar_trans (transfer_c (6*m+5) 0 e)
  rw [show (0:ℕ) + (6*m+5) = 3*(2*m+1)+2 from by ring]
  apply stepStar_trans (blockChain (2*m+1) 2 0 (e+(6*m+5)))
  rw [show (0:ℕ) + (2*m+1) = 2*m+1 from by ring,
      show e+(6*m+5) = (e+6*m+4)+1 from by ring]
  apply stepStar_trans (tailR2 (2*m+1) (e+6*m+4))
  rw [show (6*m+7:ℕ) = 4 + 4*0 + 3*(2*m+1) from by ring]
  exact drain (0 + 2*(2*m+1)) 4 0 (2*m+1) (e+6*m+4) (e+4*m+3) (by ring) (by omega) (Or.inr (by omega))

/-- `(6m+7,0,0,0,e) ⊢* (6m+11,0,0,0,e+4m+4)` (`a ≡ 1 (mod 6)`, `a += 4`). -/
theorem macro_true_star (m e : ℕ) :
    (⟨6*m+7, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨6*m+11, 0, 0, 0, e+4*m+4⟩ := by
  apply stepStar_trans (transfer_c (6*m+7) 0 e)
  rw [show (0:ℕ) + (6*m+7) = 3*(2*m+2)+1 from by ring]
  apply stepStar_trans (blockChain (2*m+2) 1 0 (e+(6*m+7)))
  rw [show (0:ℕ) + (2*m+2) = (2*m+1)+1 from by ring]
  apply stepStar_trans (tailR1 (2*m+1) (e+(6*m+7)))
  rw [show (6*m+11:ℕ) = 0 + 4*2 + 3*(2*m+1) from by ring]
  exact drain (2 + 2*(2*m+1)) 0 2 (2*m+1) (e+(6*m+7)) (e+4*m+4) (by ring) (by omega) (Or.inr (by omega))

theorem macro_false (m e : ℕ) : (⟨6*m+5, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6*m+7, 0, 0, 0, e+4*m+3⟩ := by
  refine stepStar_stepPlus (macro_false_star m e) ?_
  simp only [ne_eq, Prod.mk.injEq]; omega

theorem macro_true (m e : ℕ) : (⟨6*m+7, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6*m+11, 0, 0, 0, e+4*m+4⟩ := by
  refine stepStar_stepPlus (macro_true_star m e) ?_
  simp only [ne_eq, Prod.mk.injEq]; omega

/-- Every canonical state steps to the next one. -/
theorem hmain : ∀ i : Bool × ℕ × ℕ, ∃ i', (C i) [fm]⊢⁺ C i' := by
  intro i
  rcases i with ⟨bt, m, e⟩
  cases bt
  · exact ⟨(true, m, e+4*m+3), macro_false m e⟩
  · exact ⟨(false, m+1, e+4*m+4), macro_true m e⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨5, 0, 0, 0, 0⟩ : Q))
  · unfold c₀; step fm; step fm; step fm; finish
  · exact progress_nonhalt_simple C (false, 0, 0) hmain

end Sz23_694_unofficial_487
