import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #404: [5/6, 49/2, 4/35, 99/7, 4/33]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  2  0
 2  0 -1 -1  0
 0  2  0 -1  1
 2 -1  0  0 -1
```

This Fractran program doesn't halt. The reachable orbit funnels into the canonical
family `(0,0,0,D,E)` (all registers zero except `d = D` and `e = E`). One super-cycle
runs four phases: an `R4`-chain pumping `d` into `b` (`b += 2`, `e += 1` per unit), then
`R5,R1,R1` rounds moving `b` into `c` (`b -= 3`, `c += 2`, `e -= 1` per round) plus a short
residue tail, then `R3,R2,R2` rounds draining `c` back into `d` (`c -= 1`, `d += 3` per
round). The net map on `(D,E)` is dispatched by `D mod 3`: if `D ≡ 1` then `D ↦ 4D+1` and
`E ↦ E + (D-1)/3`; if `D ≡ 2` then `D ↦ 4D+2` and `E ↦ E + (D-2)/3`; and `D ≡ 0` would
halt. Since `4D+1 ≡ 2` and `4D+2 ≡ 1` modulo 3, the residue of `D` alternates `2,1,2,1,…`
and starting from the first canonical state `D = 2` it never becomes `0`, so the halting
branch is never reached and `D` grows without bound. The two macros below (`macro2` for
`D = 3k+2`, `macro1` for `D = 3k+1`) prove one super-cycle for each residue class, and
`progress_nonhalt_simple` threads them together over a `Bool × ℕ × ℕ` parameter tracking
(residue class, k, E).

Author: Claude
Tokens used: 98330
-/

namespace Sz23_694_unofficial_404

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-! ### Atomic step lemmas (each generic over its symbolic registers). -/

/-- `R1`: `a,b -= 1`, `c += 1` (highest priority; fires whenever `a,b ≥ 1`). -/
theorem r1step : ∀ a b c d e, (⟨a+1, b+1, c, d, e⟩ : Q) [fm]⊢ ⟨a, b, c+1, d, e⟩ := by
  intro a b c d e; rfl

/-- `R2`: `a -= 1`, `d += 2` (fires when `b = 0`). -/
theorem r2step : ∀ a c d e, (⟨a+1, 0, c, d, e⟩ : Q) [fm]⊢ ⟨a, 0, c, d+2, e⟩ := by
  intro a c d e; rfl

/-- `R3`: `c,d -= 1`, `a += 2` (fires when `a = 0`). -/
theorem r3step : ∀ b c d e, (⟨0, b, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨2, b, c, d, e⟩ := by
  intro b c d e; rfl

/-- `R4`: `d -= 1`, `b += 2`, `e += 1` (fires when `a = c = 0`). -/
theorem r4step : ∀ b d e, (⟨0, b, 0, d+1, e⟩ : Q) [fm]⊢ ⟨0, b+2, 0, d, e+1⟩ := by
  intro b d e; rfl

/-- `R5`: `b,e -= 1`, `a += 2` (fires when `a = d = 0`; `c` may be nonzero). -/
theorem r5step : ∀ b c e, (⟨0, b+1, c, 0, e+1⟩ : Q) [fm]⊢ ⟨2, b, c, 0, e⟩ := by
  intro b c e; rcases c with _ | c <;> rfl

/-! ### Phase 1: `R4`-chain pumps `d` into `b` (×2) and `e`. -/

theorem phase1 : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b+2*D, 0, 0, e+D⟩ := by
  intro D
  induction' D with D ih <;> intro b e
  · rw [show b+2*0 = b from by ring, show e+0 = e from by ring]; finish
  · apply stepStar_trans (step_stepStar (r4step b D e))
    have h := ih (b+2) (e+1)
    rw [show (b+2)+2*D = b+2*(D+1) from by ring, show (e+1)+D = e+(D+1) from by ring] at h
    exact h

/-! ### Phase 2: `R5,R1,R1` rounds move `b` into `c`. -/

/-- One round: `b -= 3`, `c += 2`, `e -= 1`. -/
theorem roundB2 : ∀ b c e, (⟨0, b+3, c, 0, e+1⟩ : Q) [fm]⊢* ⟨0, b, c+2, 0, e⟩ := by
  intro b c e
  apply stepStar_trans (step_stepStar (r5step (b+2) c e))
  apply stepStar_trans (step_stepStar (r1step 1 (b+1) c 0 e))
  exact step_stepStar (r1step 0 b (c+1) 0 e)

theorem drainB2 : ∀ k b c e, (⟨0, b+3*k, c, 0, e+k⟩ : Q) [fm]⊢* ⟨0, b, c+2*k, 0, e⟩ := by
  intro k
  induction' k with k ih <;> intro b c e
  · rw [show b+3*0 = b from by ring, show c+2*0 = c from by ring, show e+0 = e from by ring]
    finish
  · rw [show b+3*(k+1) = (b+3*k)+3 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    apply stepStar_trans (roundB2 (b+3*k) c (e+k))
    have h := ih b (c+2) e
    rw [show (c+2)+2*k = c+2*(k+1) from by ring] at h
    exact h

/-! ### Phase 3: `R3,R2,R2` rounds drain `c` back into `d`. -/

/-- One round: `c -= 1`, `d += 3`. -/
theorem roundC : ∀ c d e, (⟨0, 0, c+1, d+1, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d+4, e⟩ := by
  intro c d e
  apply stepStar_trans (step_stepStar (r3step 0 c d e))
  apply stepStar_trans (step_stepStar (r2step 1 c d e))
  exact step_stepStar (r2step 0 c (d+2) e)

theorem phase3 : ∀ C d e, (⟨0, 0, C, d+1, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, (d+1)+3*C, e⟩ := by
  intro C
  induction' C with C ih <;> intro d e
  · rw [show (d+1)+3*0 = d+1 from by ring]; finish
  · apply stepStar_trans (roundC C d e)
    have h := ih (d+3) e
    rw [show (d+3+1)+3*C = (d+1)+3*(C+1) from by ring] at h
    exact h

/-! ### Canonical-to-canonical macros. -/

/-- Super-cycle for `D = 3k+2` (residue class `false → true`). -/
theorem macro2 : ∀ k E, (⟨0, 0, 0, 3*k+2, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*(4*k+3)+1, k+E⟩ := by
  intro k E
  rw [Nat.add_comm k E]
  have hp1 := phase1 (3*k+2) 0 E
  rw [show (0:ℕ)+2*(3*k+2) = 1+3*(2*k+1) from by ring,
      show E+(3*k+2) = (E+k+1)+(2*k+1) from by ring] at hp1
  have hd := drainB2 (2*k+1) 1 0 (E+k+1)
  rw [show (0:ℕ)+2*(2*k+1) = 4*k+2 from by ring] at hd
  have hA := stepStar_trans hp1 hd
  have ht1 := r5step 0 (4*k+2) (E+k)
  have ht2 := r2step 1 (4*k+2) 0 (E+k)
  have ht3 := r2step 0 (4*k+2) 2 (E+k)
  have hp3 := phase3 (4*k+2) 3 (E+k)
  rw [show (3+1)+3*(4*k+2) = 3*(4*k+3)+1 from by ring] at hp3
  exact stepStar_stepPlus_stepPlus hA
    (step_stepPlus_stepPlus ht1
      (step_stepPlus_stepPlus ht2
        (step_stepStar_stepPlus ht3 hp3)))

/-- Super-cycle for `D = 3k+1` (residue class `true → false`). -/
theorem macro1 : ∀ k E, (⟨0, 0, 0, 3*k+1, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*(4*k+1)+2, k+E⟩ := by
  intro k E
  rw [Nat.add_comm k E]
  have hp1 := phase1 (3*k+1) 0 E
  rw [show (0:ℕ)+2*(3*k+1) = 2+3*(2*k) from by ring,
      show E+(3*k+1) = (E+k+1)+(2*k) from by ring] at hp1
  have hd := drainB2 (2*k) 2 0 (E+k+1)
  rw [show (0:ℕ)+2*(2*k) = 4*k from by ring] at hd
  have hA := stepStar_trans hp1 hd
  have ht1 := r5step 1 (4*k) (E+k)
  have ht2 := r1step 1 0 (4*k) 0 (E+k)
  have ht3 := r2step 0 (4*k+1) 0 (E+k)
  have hp3 := phase3 (4*k+1) 1 (E+k)
  rw [show (1+1)+3*(4*k+1) = 3*(4*k+1)+2 from by ring] at hp3
  exact stepStar_stepPlus_stepPlus hA
    (step_stepPlus_stepPlus ht1
      (step_stepPlus_stepPlus ht2
        (step_stepStar_stepPlus ht3 hp3)))

/-! ### Non-halting. -/

/-- Canonical states, indexed by residue class (`false`: `D = 3k+2`; `true`: `D = 3k+1`),
counter `k`, and accumulator `E`. -/
def C : Bool × ℕ × ℕ → Q
  | (false, k, E) => ⟨0, 0, 0, 3*k+2, E⟩
  | (true, k, E) => ⟨0, 0, 0, 3*k+1, E⟩

theorem h_main : ∀ i : Bool × ℕ × ℕ, ∃ i', (C i) [fm]⊢⁺ C i' := by
  rintro ⟨b, k, E⟩
  cases b
  · exact ⟨(true, 4*k+3, k+E), macro2 k E⟩
  · exact ⟨(false, 4*k+1, k+E), macro1 k E⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := C (false, 0, 0)) (by execute fm 1)
  exact progress_nonhalt_simple C (false, 0, 0) h_main

end Sz23_694_unofficial_404
