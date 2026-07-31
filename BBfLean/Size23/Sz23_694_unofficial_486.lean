import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #486: [7/15, 3/14, 16/33, 5/2, 66/5]

Vector representation:
```
 0 -1 -1  1  0
-1  1  0 -1  0
 4 -1  0  0 -1
-1  0  1  0  0
 1  1 -1  0  1
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the orbit is recurrent on the canonical family
`(a,0,0,0,0)` with `a` coprime to `6` (`a ≡ 1` or `5 (mod 6)`), starting from
`a = 5`. Each canonical state first `R4`-drains `a` into `c`, giving `(0,0,a,0,0)`.
A four-rule "block" (`R5,R1,R2,R1`) then repeats, mapping `(0,0,c+3,d,e)` to
`(0,0,c,d+1,e+1)`, converting `a = 3q+r` into `(0,0,r,q,q)`. A short opening
(`R5,R1,R2,R1` for `r=2`; `R5,R2` for `r=1`) enters an interleaved drain of
`R2`/`R3` with `c = 0`: while `d ≥ 1` and `a ≥ 1`, `R2` moves `d` into `b`; when
`a` runs out, `R3` refills `a` by `4` while draining `b`/`e`; when `d` hits `0`
the remaining `b`/`e` drain by `R3`. The conserved count `e = b + d` makes this
drain land cleanly on the next canonical `(a',0,0,0,0)` with `a' = a+2` when
`a ≡ 5 (mod 6)` and `a' = a+4` when `a ≡ 1 (mod 6)`. Thus `a` runs through
`5,7,11,13,17,19,…` forever, so the machine never halts.

Author: Claude
Tokens used: 94175
-/

namespace Sz23_694_unofficial_486

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e+1⟩
  | _ => none

/-- Canonical family indexed by residue flag and counter. -/
def C : Bool × ℕ → Q
  | (false, m) => ⟨6*m+5, 0, 0, 0, 0⟩
  | (true, m) => ⟨6*m+7, 0, 0, 0, 0⟩

/-! ## Robust single-step lemmas (handle symbolic registers) -/

theorem sR4 (n a : ℕ) : (⟨n+1, 0, a, 0, 0⟩ : Q) [fm]⊢ ⟨n, 0, a+1, 0, 0⟩ := by
  cases a <;> rfl

theorem sR2 (a b d e : ℕ) : (⟨a+1, b, 0, d+1, e⟩ : Q) [fm]⊢ ⟨a, b+1, 0, d, e⟩ := by
  cases b <;> rfl

theorem sR3a0 (b d e : ℕ) : (⟨0, b+1, 0, d, e+1⟩ : Q) [fm]⊢ ⟨4, b, 0, d, e⟩ := by
  cases d <;> rfl

theorem sR3d0 (a b e : ℕ) : (⟨a, b+1, 0, 0, e+1⟩ : Q) [fm]⊢ ⟨a+4, b, 0, 0, e⟩ := by
  cases a <;> rfl

/-! ## Phase lemmas -/

/-- `R4` chain: drain `a` into `c`. -/
theorem transfer_c : ∀ n a, (⟨n, 0, a, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, a+n, 0, 0⟩ := by
  intro n; induction' n with n ih <;> intro a
  · finish
  · apply stepStar_trans (step_stepStar (sR4 n a))
    rw [show a+(n+1) = (a+1)+n from by ring]
    exact ih (a+1)

/-- Block chain (`R5,R1,R2,R1` repeated): `(0,0,3q+c,d,e) ⊢* (0,0,c,d+q,e+q)`. -/
theorem blockChain : ∀ q c d e, (⟨0, 0, 3*q+c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d+q, e+q⟩ := by
  intro q; induction' q with q ih <;> intro c d e
  · rw [show 3*0+c = c from by ring]; finish
  · rw [show 3*(q+1)+c = (3*q+c)+3 from by ring]
    step fm; step fm; step fm; step fm
    rw [show d+(q+1) = (d+1)+q from by ring, show e+(q+1) = (e+1)+q from by ring]
    exact ih c (d+1) (e+1)

/-- Interleaved `R2`/`R3` drain: `(a,b,0,d,e) ⊢* (a+4b+3d,0,0,0,0)` when `e = b+d`. -/
theorem drain : ∀ N, ∀ a b d e, b + 2*d = N → e = b + d → (d = 0 ∨ 1 ≤ a + b) →
    (⟨a, b, 0, d, e⟩ : Q) [fm]⊢* ⟨a + 4*b + 3*d, 0, 0, 0, 0⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b d e hN he hH
  rcases d with _ | d'
  · rcases b with _ | b'
    · have he0 : e = 0 := by omega
      subst he0
      rw [show a + 4*0 + 3*0 = a from by ring]
      finish
    · have hee : e = b' + 1 := by omega
      subst hee
      apply stepStar_trans (step_stepStar (sR3d0 a b' b'))
      rw [show a + 4*(b'+1) + 3*0 = (a+4) + 4*b' + 3*0 from by ring]
      exact ih b' (by omega) (a+4) b' 0 b' (by ring) (by omega) (Or.inl rfl)
  · rcases a with _ | a'
    · rcases b with _ | b''
      · rcases hH with h | h <;> omega
      · have hee : e = (b'' + (d'+1)) + 1 := by omega
        subst hee
        apply stepStar_trans (step_stepStar (sR3a0 b'' (d'+1) (b''+(d'+1))))
        rw [show (0:ℕ) + 4*(b''+1) + 3*(d'+1) = 4 + 4*b'' + 3*(d'+1) from by ring]
        exact ih (b'' + 2*(d'+1)) (by omega) 4 b'' (d'+1) (b''+(d'+1))
          (by ring) (by omega) (Or.inr (by omega))
    · apply stepStar_trans (step_stepStar (sR2 a' b d' e))
      rw [show (a'+1) + 4*b + 3*(d'+1) = a' + 4*(b+1) + 3*d' from by ring]
      exact ih ((b+1) + 2*d') (by omega) a' (b+1) d' e (by ring) (by omega) (Or.inr (by omega))

/-! ## Canonical macros -/

/-- `(6m+5,0,0,0,0) ⊢* (6m+7,0,0,0,0)` (`a ≡ 5 (mod 6)`, `a += 2`). -/
theorem macro_false_star (m : ℕ) : (⟨6*m+5, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨6*m+7, 0, 0, 0, 0⟩ := by
  apply stepStar_trans (transfer_c (6*m+5) 0)
  rw [show (0:ℕ) + (6*m+5) = 3*(2*m+1)+2 from by ring]
  apply stepStar_trans (blockChain (2*m+1) 2 0 0)
  rw [show (0:ℕ) + (2*m+1) = 2*m+1 from by ring]
  step fm; step fm; step fm; step fm
  rw [show (6*m+7:ℕ) = 4 + 4*0 + 3*(2*m+1) from by ring]
  exact drain (0 + 2*(2*m+1)) 4 0 (2*m+1) (2*m+1) (by ring) (by ring) (Or.inr (by omega))

/-- `(6m+7,0,0,0,0) ⊢* (6m+11,0,0,0,0)` (`a ≡ 1 (mod 6)`, `a += 4`). -/
theorem macro_true_star (m : ℕ) : (⟨6*m+7, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨6*m+11, 0, 0, 0, 0⟩ := by
  apply stepStar_trans (transfer_c (6*m+7) 0)
  rw [show (0:ℕ) + (6*m+7) = 3*(2*m+2)+1 from by ring]
  apply stepStar_trans (blockChain (2*m+2) 1 0 0)
  rw [show (0:ℕ) + (2*m+2) = 2*m+2 from by ring]
  step fm; step fm
  rw [show (6*m+11:ℕ) = 0 + 4*2 + 3*(2*m+1) from by ring]
  exact drain (2 + 2*(2*m+1)) 0 2 (2*m+1) (2*m+3) (by ring) (by ring) (Or.inr (by omega))

theorem macro_false (m : ℕ) : (⟨6*m+5, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6*m+7, 0, 0, 0, 0⟩ := by
  refine stepStar_stepPlus (macro_false_star m) ?_
  simp only [ne_eq, Prod.mk.injEq]; omega

theorem macro_true (m : ℕ) : (⟨6*m+7, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6*m+11, 0, 0, 0, 0⟩ := by
  refine stepStar_stepPlus (macro_true_star m) ?_
  simp only [ne_eq, Prod.mk.injEq]; omega

/-- Every canonical state steps to the next one. -/
theorem hmain : ∀ i : Bool × ℕ, ∃ i', (C i) [fm]⊢⁺ C i' := by
  intro i
  rcases i with ⟨bt, m⟩
  cases bt
  · exact ⟨(true, m), macro_false m⟩
  · exact ⟨(false, m+1), macro_true m⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨5, 0, 0, 0, 0⟩ : Q))
  · unfold c₀; step fm; step fm; step fm; finish
  · exact progress_nonhalt_simple C (false, 0) hmain

end Sz23_694_unofficial_486
