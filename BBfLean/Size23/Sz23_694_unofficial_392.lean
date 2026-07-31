import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #392: [5/6, 4/35, 49/2, 99/7, 4/33]

Vector representation:
```
-1 -1  1  0  0
 2  0 -1 -1  0
-1  0  0  2  0
 0  2  0 -1  1
 2 -1  0  0 -1
```

This Fractran program doesn't halt. The reachable orbit funnels into the canonical
family `(0,0,0,D,E)` (all registers zero except `d = D` and `e = E`). One super-cycle
(R4-chain, then interleaved R5/R1 rounds, then interleaved R3/R2 rounds, then an R3
drain) maps `(0,0,0,D,E)` forward according to `D mod 3`: if `D ≡ 1 (mod 3)` then
`D ↦ 4D+1` and `E ↦ E + (D-1)/3`; if `D ≡ 2 (mod 3)` then `D ↦ 4D+2` and
`E ↦ E + (D-2)/3`; and `D ≡ 0 (mod 3)` would halt. Since `4D+1 ≡ 2` and `4D+2 ≡ 1`
modulo 3, the residue of `D` alternates `2,1,2,1,…` and starting from the first
canonical state `D = 2` it never becomes `0`, so the halting branch is never reached
and `D` grows without bound. The two macros below (`macro2` for `D = 3k+2`, `macro1`
for `D = 3k+1`) prove one super-cycle for each residue class, and `progress_nonhalt_simple`
threads them together over a `Bool × ℕ × ℕ` parameter tracking (residue class, k, E).

Author: Claude
Tokens used: 132657
-/

namespace Sz23_694_unofficial_392

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- Canonical states, indexed by residue class (`false`: `D = 3k+2`; `true`: `D = 3k+1`),
counter `k`, and accumulator `E`. -/
def C : Bool × ℕ × ℕ → Q
  | (false, k, E) => ⟨0, 0, 0, 3*k+2, E⟩
  | (true, k, E) => ⟨0, 0, 0, 3*k+1, E⟩

/-- R4-chain: drain `d` into `b` (×2) and `e` while `a = c = 0`. -/
theorem phase1 : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b+2*D, 0, 0, e+D⟩ := by
  intro D
  induction' D with D ih <;> intro b e
  · finish
  · step fm
    apply stepStar_trans (ih (b+2) (e+1))
    ring_nf
    finish

/-- Interleaved R5/R1 rounds: each round removes `3` from `b`, `1` from `e`, adds `2` to `c`. -/
theorem phase2 : ∀ n b c e, (⟨0, b+3*n, c, 0, e+n⟩ : Q) [fm]⊢* ⟨0, b, c+2*n, 0, e⟩ := by
  intro n
  induction' n with n ih <;> intro b c e
  · finish
  · rw [show b+3*(n+1) = (b+3*n+2)+1 from by ring, show e+(n+1) = (e+n)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih b (c+2) e)
    ring_nf
    finish

/-- Interleaved R3/R2 rounds: each round removes `2` from `c`, adds `3` to `a`. -/
theorem phase3 : ∀ n A c e, (⟨A+1, 0, c+2*n, 0, e⟩ : Q) [fm]⊢* ⟨A+1+3*n, 0, c, 0, e⟩ := by
  intro n
  induction' n with n ih <;> intro A c e
  · finish
  · rw [show c+2*(n+1) = (c+2*n)+2 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (A+3) c e)
    ring_nf
    finish

/-- R3-drain: turn all of `a` into `d` (×2). -/
theorem phase4 : ∀ A d e, (⟨A+1, 0, 0, d, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+2*(A+1), e⟩ := by
  intro A
  induction' A with A ih <;> intro d e
  · step fm
    finish
  · step fm
    apply stepStar_trans (stepPlus_stepStar (ih (d+2) e))
    ring_nf
    finish

/-- Generic R5 step (kept explicit because `c` may be a symbolic non-variable term). -/
theorem sR5 : ∀ b c e, (⟨0, b+1, c, 0, e+1⟩ : Q) [fm]⊢ ⟨2, b, c, 0, e⟩ := by
  intro b c e; rcases c with _ | c <;> rfl

/-- Generic R2 step (kept explicit because `a` may be a symbolic non-variable term). -/
theorem sR2 : ∀ a c d e, (⟨a, 0, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨a+2, 0, c, d, e⟩ := by
  intro a c d e; rcases a with _ | a <;> rfl

/-- Super-cycle for `D = 3k+2` (residue class `false → true`). -/
theorem macro2 : ∀ k E, (⟨0, 0, 0, 3*k+2, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*(4*k+3)+1, k+E⟩ := by
  intro k E
  apply stepStar_stepPlus_stepPlus (c₂ := (⟨6*k+5, 0, 0, 0, k+E⟩ : Q))
  · apply stepStar_trans (phase1 (3*k+2) 0 E)
    rw [show (0:ℕ)+2*(3*k+2) = 1+3*(2*k+1) from by ring,
        show E+(3*k+2) = (k+1+E)+(2*k+1) from by ring]
    apply stepStar_trans (phase2 (2*k+1) 1 0 (k+1+E))
    rw [show (0:ℕ)+2*(2*k+1) = 4*k+2 from by ring, show k+1+E = (k+E)+1 from by ring]
    step fm
    rw [show (4*k+2:ℕ) = 0+2*(2*k+1) from by ring]
    apply stepStar_trans (phase3 (2*k+1) 1 0 (k+E))
    rw [show (1:ℕ)+1+3*(2*k+1) = 6*k+5 from by ring]
    finish
  · have h := phase4 (6*k+4) 0 (k+E)
    rwa [show (0:ℕ)+2*((6*k+4)+1) = 3*(4*k+3)+1 from by ring] at h

/-- Super-cycle for `D = 3k+1` (residue class `true → false`). -/
theorem macro1 : ∀ k E, (⟨0, 0, 0, 3*k+1, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*(4*k+1)+2, k+E⟩ := by
  intro k E
  apply stepStar_stepPlus_stepPlus (c₂ := (⟨6*k+2, 0, 0, 1, k+E⟩ : Q))
  · apply stepStar_trans (phase1 (3*k+1) 0 E)
    rw [show (0:ℕ)+2*(3*k+1) = 2+3*(2*k) from by ring,
        show E+(3*k+1) = (k+1+E)+(2*k) from by ring]
    apply stepStar_trans (phase2 (2*k) 2 0 (k+1+E))
    rw [show (0:ℕ)+2*(2*k) = 4*k from by ring, show k+1+E = (k+E)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5 1 (4*k) (k+E)))
    step fm
    rw [show (4*k+1:ℕ) = 1+2*(2*k) from by ring]
    apply stepStar_trans (phase3 (2*k) 0 1 (k+E))
    rw [show (0:ℕ)+1+3*(2*k) = 6*k+1 from by ring]
    step fm
    apply stepStar_trans (step_stepStar (sR2 (6*k) 0 1 (k+E)))
    finish
  · have h := phase4 (6*k+1) 1 (k+E)
    rwa [show (1:ℕ)+2*((6*k+1)+1) = 3*(4*k+1)+2 from by ring] at h

theorem h_main : ∀ i : Bool × ℕ × ℕ, ∃ i', (C i) [fm]⊢⁺ C i' := by
  rintro ⟨b, k, E⟩
  cases b
  · exact ⟨(true, 4*k+3, k+E), macro2 k E⟩
  · exact ⟨(false, 4*k+1, k+E), macro1 k E⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := C (false, 0, 0)) (by execute fm 1)
  exact progress_nonhalt_simple C (false, 0, 0) h_main

end Sz23_694_unofficial_392
