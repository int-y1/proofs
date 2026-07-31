import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #381: [5/6, 3/35, 2401/33, 2/7, 231/2]

Vector representation:
```
-1 -1  1  0  0
 0  1 -1 -1  0
 0 -1  0  4 -1
 1  0  0 -1  0
-1  1  0  1  1
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the orbit is recurrent on the canonical family
`(0,0,0,d,0)` with `d` coprime to `6` (`d ≡ 1` or `5 (mod 6)`), starting from
`d = 5`. Each canonical state first `R4`-drains `d` into `a`, giving `(d,0,0,0,0)`.
A four-rule "block" (`R5,R1,R2,R1`) then repeats, mapping `(a+3,0,c,0,e)` to
`(a,0,c+1,0,e+1)`, converting `a = 3q+r` into `(r,0,q,0,q)`. A short opening
(`R5[,R1]`) enters an interleaved drain of `R2`/`R3`: `R2` moves `c` into `b`
while decrementing `d`, and when `d` hits `0` an `R3` refills `d` by `4` while
draining `b`/`e`. The conserved counts (`q` copies of `R2`, `q+·` of `R3`) make
this drain land cleanly on the next canonical `(0,0,0,d',0)` with `d' = d+2` when
`d ≡ 5 (mod 6)` and `d' = d+4` when `d ≡ 1 (mod 6)`. Thus `d` runs through
`5,7,11,13,17,19,…` forever, so the machine never halts.

Author: Claude
Tokens used: 143755
-/

namespace Sz23_694_unofficial_381

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d+4, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e+1⟩
  | _ => none

/-- Canonical family indexed by residue flag and counter. -/
def C : Bool × ℕ → Q
  | (false, m) => ⟨0, 0, 0, 6*m+5, 0⟩
  | (true, m) => ⟨0, 0, 0, 6*m+7, 0⟩

/-! ## Robust single-step lemmas (handle symbolic registers) -/

theorem sR4 (a n : ℕ) : (⟨a, 0, 0, n+1, 0⟩ : Q) [fm]⊢ ⟨a+1, 0, 0, n, 0⟩ := by
  cases a <;> rfl

theorem sR2 (b c d e : ℕ) : (⟨0, b, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨0, b+1, c, d, e⟩ := by
  cases b <;> rfl

theorem sR3c0 (b d e : ℕ) : (⟨0, b+1, 0, d, e+1⟩ : Q) [fm]⊢ ⟨0, b, 0, d+4, e⟩ := by
  cases d <;> rfl

theorem sR3d0 (b c e : ℕ) : (⟨0, b+1, c, 0, e+1⟩ : Q) [fm]⊢ ⟨0, b, c, 4, e⟩ := by
  cases c <;> rfl

/-! ## Phase lemmas -/

/-- `R4` chain: drain `d` into `a`. -/
theorem transfer_d : ∀ n a, (⟨a, 0, 0, n, 0⟩ : Q) [fm]⊢* ⟨a+n, 0, 0, 0, 0⟩ := by
  intro n; induction' n with n ih <;> intro a
  · finish
  · apply stepStar_trans (step_stepStar (sR4 a n))
    rw [show a+(n+1) = (a+1)+n from by ring]
    exact ih (a+1)

/-- Block chain (`R5,R1,R2,R1` repeated): `(3q+a,0,c,0,e) ⊢* (a,0,c+q,0,e+q)`. -/
theorem blockChain : ∀ q a c e, (⟨3*q+a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c+q, 0, e+q⟩ := by
  intro q; induction' q with q ih <;> intro a c e
  · rw [show 3*0+a = a from by ring]; finish
  · rw [show 3*(q+1)+a = (3*q+a)+3 from by ring]
    step fm; step fm; step fm; step fm
    rw [show c+(q+1) = (c+1)+q from by ring, show e+(q+1) = (e+1)+q from by ring]
    exact ih a (c+1) (e+1)

/-- Interleaved `R2`/`R3` drain: `(0,b,c,d,b+c) ⊢* (0,0,0,d+4b+3c,0)`. -/
theorem drain : ∀ N, ∀ b c d e, b + 2*c = N → e = b + c → (c = 0 ∨ 1 ≤ b + d) →
    (⟨0, b, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 4*b + 3*c, 0⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro b c d e hN he hH
  rcases c with _ | c'
  · rcases b with _ | b'
    · have he0 : e = 0 := by omega
      subst he0
      rw [show d + 4*0 + 3*0 = d from by ring]
      finish
    · have hee : e = b' + 1 := by omega
      subst hee
      apply stepStar_trans (step_stepStar (sR3c0 b' d b'))
      rw [show d + 4*(b'+1) + 3*0 = (d+4) + 4*b' + 3*0 from by ring]
      exact ih b' (by omega) b' 0 (d+4) b' (by ring) (by omega) (Or.inl rfl)
  · rcases d with _ | d'
    · rcases b with _ | b''
      · rcases hH with h | h <;> omega
      · have hee : e = (b'' + c' + 1) + 1 := by omega
        subst hee
        apply stepStar_trans (step_stepStar (sR3d0 b'' (c'+1) (b''+c'+1)))
        rw [show (0:ℕ) + 4*(b''+1) + 3*(c'+1) = 4 + 4*b'' + 3*(c'+1) from by ring]
        exact ih (b'' + 2*(c'+1)) (by omega) b'' (c'+1) 4 (b''+c'+1)
          (by ring) (by omega) (Or.inr (by omega))
    · apply stepStar_trans (step_stepStar (sR2 b c' d' e))
      rw [show (d'+1) + 4*b + 3*(c'+1) = d' + 4*(b+1) + 3*c' from by ring]
      exact ih ((b+1) + 2*c') (by omega) (b+1) c' d' e (by ring) (by omega) (Or.inr (by omega))

/-! ## Canonical macros -/

/-- `(0,0,0,6m+5,0) ⊢* (0,0,0,6m+7,0)` (`d ≡ 5 (mod 6)`, `d += 2`). -/
theorem macro1_star (m : ℕ) : (⟨0, 0, 0, 6*m+5, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*m+7, 0⟩ := by
  apply stepStar_trans (transfer_d (6*m+5) 0)
  rw [show 0 + (6*m+5) = 3*(2*m+1) + 2 from by ring]
  apply stepStar_trans (blockChain (2*m+1) 2 0 0)
  rw [show (0:ℕ) + (2*m+1) = 2*m+1 from by ring]
  step fm; step fm
  rw [show (6*m+7:ℕ) = 1 + 4*0 + 3*((2*m+1)+1) from by ring]
  exact drain (0 + 2*((2*m+1)+1)) 0 ((2*m+1)+1) 1 ((2*m+1)+1)
    (by ring) (by ring) (Or.inr (by omega))

/-- `(0,0,0,6m+7,0) ⊢* (0,0,0,6m+11,0)` (`d ≡ 1 (mod 6)`, `d += 4`). -/
theorem macro2_star (m : ℕ) : (⟨0, 0, 0, 6*m+7, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*m+11, 0⟩ := by
  apply stepStar_trans (transfer_d (6*m+7) 0)
  rw [show 0 + (6*m+7) = 3*(2*m+2) + 1 from by ring]
  apply stepStar_trans (blockChain (2*m+2) 1 0 0)
  rw [show (0:ℕ) + (2*m+2) = 2*m+2 from by ring]
  step fm
  rw [show (6*m+11:ℕ) = 1 + 4*1 + 3*(2*m+2) from by ring]
  exact drain (1 + 2*(2*m+2)) 1 (2*m+2) 1 ((2*m+2)+1)
    (by ring) (by ring) (Or.inr (by omega))

theorem macro1 (m : ℕ) : (⟨0, 0, 0, 6*m+5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+7, 0⟩ := by
  refine stepStar_stepPlus (macro1_star m) ?_
  simp only [ne_eq, Prod.mk.injEq]; omega

theorem macro2 (m : ℕ) : (⟨0, 0, 0, 6*m+7, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+11, 0⟩ := by
  refine stepStar_stepPlus (macro2_star m) ?_
  simp only [ne_eq, Prod.mk.injEq]; omega

/-- Every canonical state steps to the next one. -/
theorem hmain : ∀ i : Bool × ℕ, ∃ i', (C i) [fm]⊢⁺ C i' := by
  intro i
  rcases i with ⟨bt, m⟩
  cases bt
  · exact ⟨(true, m), macro1 m⟩
  · exact ⟨(false, m+1), macro2 m⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 5, 0⟩ : Q))
  · unfold c₀; step fm; step fm; finish
  · exact progress_nonhalt_simple C (false, 0) hmain

end Sz23_694_unofficial_381
