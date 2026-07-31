import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #303: [4/105, 55/3, 27/2, 7/605, 3/5]

Vector representation:
```
 2 -1 -1 -1  0
 0 -1  1  0  1
-1  3  0  0  0
 0  0 -1  1 -2
 0  1 -1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(A,K) = (A,0,0,0,K)` with invariant
`A ≥ K+1`, starting at `(1,0,0,0,0)`. Each canonical state runs a macro
`(A,0,0,0,K) ⊢⁺ (⌊(5A+K)/2⌋, 0,0,0, K+1)` in four phases: a pump phase
(`R3` then three `R2` per unit of `A`) reaching `(0,0,3A,0,K+3A)`, an `R4` drain
`(0,0,3A,0,K+3A) ⊢* (0,0,C,D,E)` (with `E = (K+3A) mod 2 ∈ {0,1}`), a two-step bridge
`R5,R1` into a state with a positive first register, and a phase-3 drain that empties `c`
and `d` back into the first register (`R3`/`R1`/`R2` rounds preserving `3a+b+c+4d`,
so the final first register is `a+(c+4d)/3`). The map is `A ↦ ⌊(5A+K)/2⌋` with `K↦K+1`,
which keeps `A ≥ K+1` forever, so the machine never halts (orbit
`(1,0,0,0,0)→(2,0,0,0,1)→(5,0,0,0,2)→(13,0,0,0,3)→(34,0,0,0,4)→…`).

Author: Claude
Tokens used: 137956
-/

namespace Sz23_694_unofficial_303

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b, c+1, d, e+2⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase 1 (pump): each unit of `A` runs `R3` then three `R2`, moving `A` into `c` and `e`
(3 each). `d = 0` throughout so `R1` never fires. -/
theorem phase1 : ∀ A c e, ((A, 0, c, 0, e) : Q) [fm]⊢* (0, 0, c + 3 * A, 0, e + 3 * A) := by
  intro A
  induction A with
  | zero => intro c e; rw [show c + 3 * 0 = c from by ring, show e + 3 * 0 = e from by ring]; exists 0
  | succ A ih =>
    intro c e
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c + 3) (e + 3))
    rw [show (c + 3) + 3 * A = c + 3 * (A + 1) from by ring,
        show (e + 3) + 3 * A = e + 3 * (A + 1) from by ring]
    finish

/-- Phase 2 (`R4` drain): fire `R4` `n` times, moving `2n` from `e` and `n` from `c` into `d`. -/
theorem phase2 : ∀ n c d e, ((0, 0, c + n, d, e + 2 * n) : Q) [fm]⊢* (0, 0, c, d + n, e) := by
  intro n
  induction n with
  | zero =>
    intro c d e
    rw [show c + 0 = c from by ring, show d + 0 = d from by ring, show e + 2 * 0 = e from by ring]
    exists 0
  | succ n ih =>
    intro c d e
    rw [show c + (n + 1) = (c + n) + 1 from by ring,
        show e + 2 * (n + 1) = (e + 2 * n) + 2 from by ring]
    step fm
    apply stepStar_trans (ih c (d + 1) e)
    rw [show (d + 1) + n = d + (n + 1) from by ring]
    finish

/-- Bridge step `R5`: valid only while `e ≤ 1` (else `R4` would fire). -/
theorem r5step (cc dd E : ℕ) (hE : E ≤ 1) :
    ((0, 0, cc + 2, dd + 1, E) : Q) [fm]⊢ (0, 1, cc + 1, dd + 1, E) := by
  interval_cases E <;> rfl

/-- Bridge step `R1`: consumes the injected `b`, `c`, `d` giving `+2` to the first register. -/
theorem r1step (cc dd E : ℕ) :
    ((0, 1, cc + 1, dd + 1, E) : Q) [fm]⊢ (2, 0, cc, dd, E) := by rfl

/-- Phase 3 (drain): with `a ≥ 1`, `c ≤ d`, `3 ∣ (c+d)`, the interleaved `R3`/`R1`/`R2` rounds
drain `c` and `d` into the first register, preserving `3a+c+4d`. -/
theorem drain : ∀ d c a e, c ≤ d → (c + d) % 3 = 0 →
    ∃ a' e', ((a + 1, 0, c, d, e) : Q) [fm]⊢* (a', 0, 0, 0, e') ∧
      3 * a' = 3 * (a + 1) + c + 4 * d ∧ e' + c = e + d := by
  intro d
  induction' d using Nat.strongRecOn with d ih
  intro c a e hcd hmod
  rcases c with _ | _ | _ | c
  · -- c = 0
    rcases d with _ | _ | _ | dd
    · -- d = 0: done
      refine ⟨a + 1, e, ?_, by ring, by ring⟩
      exists 0
    · exfalso; omega
    · exfalso; omega
    · -- d = dd + 3
      obtain ⟨a', e', hstar, h3a, he'⟩ :=
        ih (dd + 2) (by omega) 1 (a + 1) (e + 2) (by omega) (by omega)
      refine ⟨a', e', ?_, by omega, by omega⟩
      step fm; step fm; step fm; step fm
      exact hstar
  · -- c = 1
    rcases d with _ | _ | dd
    · exfalso; omega
    · exfalso; omega
    · -- d = dd + 2
      obtain ⟨a', e', hstar, h3a, he'⟩ :=
        ih dd (by omega) 0 (a + 3) (e + 1) (by omega) (by omega)
      refine ⟨a', e', ?_, by omega, by omega⟩
      step fm; step fm; step fm; step fm
      exact hstar
  · -- c = 2
    rcases d with _ | _ | dd
    · exfalso; omega
    · exfalso; omega
    · -- d = dd + 2
      obtain ⟨a', e', hstar, h3a, he'⟩ :=
        ih dd (by omega) 1 (a + 3) (e + 1) (by omega) (by omega)
      refine ⟨a', e', ?_, by omega, by omega⟩
      step fm; step fm; step fm; step fm
      exact hstar
  · -- c = c + 3
    obtain ⟨dd, rfl⟩ : ∃ dd, d = dd + 3 := ⟨d - 3, by omega⟩
    obtain ⟨a', e', hstar, h3a, he'⟩ :=
      ih dd (by omega) c (a + 5) e (by omega) (by omega)
    refine ⟨a', e', ?_, by omega, by omega⟩
    step fm; step fm; step fm; step fm
    exact hstar

/-- The macro: one canonical step `(A,0,0,0,K) ⊢⁺ (A',0,0,0,K+1)` with `A' ≥ K+2`. -/
theorem macroStep (A K : ℕ) (hK : K + 1 ≤ A) :
    ∃ A', K + 2 ≤ A' ∧ ((A, 0, 0, 0, K) : Q) [fm]⊢⁺ (A', 0, 0, 0, K + 1) := by
  have H1 : ((A, 0, 0, 0, K) : Q) [fm]⊢* (0, 0, 3 * A, 0, K + 3 * A) := by
    have h := phase1 A 0 K
    rwa [show (0 : ℕ) + 3 * A = 3 * A from by ring] at h
  rcases Nat.even_or_odd (K + 3 * A) with ⟨D, hD⟩ | ⟨D, hD⟩
  · -- even: E = 0
    obtain ⟨C, hC⟩ : ∃ C, 3 * A = C + D := ⟨3 * A - D, by omega⟩
    have H2 : ((0, 0, 3 * A, 0, K + 3 * A) : Q) [fm]⊢* (0, 0, C, D, 0) := by
      have h := phase2 D C 0 0
      rwa [show C + D = 3 * A from hC.symm, show (0 : ℕ) + 2 * D = K + 3 * A from by omega,
           show (0 : ℕ) + D = D from by ring] at h
    obtain ⟨cc, hcc⟩ : ∃ cc, C = cc + 2 := ⟨C - 2, by omega⟩
    obtain ⟨dd, hdd⟩ : ∃ dd, D = dd + 1 := ⟨D - 1, by omega⟩
    subst hcc; subst hdd
    have Hmid : ((A, 0, 0, 0, K) : Q) [fm]⊢* (0, 0, cc + 2, dd + 1, 0) := stepStar_trans H1 H2
    have hr5 := r5step cc dd 0 (by omega)
    have hr1 := r1step cc dd 0
    obtain ⟨a', e', hstar, h3a, he'⟩ := drain dd cc 1 0 (by omega) (by omega)
    refine ⟨a', by omega, ?_⟩
    rw [show e' = K + 1 from by omega] at hstar
    exact stepStar_stepPlus_stepPlus Hmid
      (step_stepPlus_stepPlus hr5 (step_stepStar_stepPlus hr1 hstar))
  · -- odd: E = 1
    obtain ⟨C, hC⟩ : ∃ C, 3 * A = C + D := ⟨3 * A - D, by omega⟩
    have H2 : ((0, 0, 3 * A, 0, K + 3 * A) : Q) [fm]⊢* (0, 0, C, D, 1) := by
      have h := phase2 D C 0 1
      rwa [show C + D = 3 * A from hC.symm, show (1 : ℕ) + 2 * D = K + 3 * A from by omega,
           show (0 : ℕ) + D = D from by ring] at h
    obtain ⟨cc, hcc⟩ : ∃ cc, C = cc + 2 := ⟨C - 2, by omega⟩
    obtain ⟨dd, hdd⟩ : ∃ dd, D = dd + 1 := ⟨D - 1, by omega⟩
    subst hcc; subst hdd
    have Hmid : ((A, 0, 0, 0, K) : Q) [fm]⊢* (0, 0, cc + 2, dd + 1, 1) := stepStar_trans H1 H2
    have hr5 := r5step cc dd 1 (by omega)
    have hr1 := r1step cc dd 1
    obtain ⟨a', e', hstar, h3a, he'⟩ := drain dd cc 1 1 (by omega) (by omega)
    refine ⟨a', by omega, ?_⟩
    rw [show e' = K + 1 from by omega] at hstar
    exact stepStar_stepPlus_stepPlus Hmid
      (step_stepPlus_stepPlus hr5 (step_stepStar_stepPlus hr1 hstar))

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fm := fm) (P := fun q ↦ ∃ A K, q = ((A, 0, 0, 0, K) : Q) ∧ K + 1 ≤ A)
  · rintro c ⟨A, K, rfl, hK⟩
    obtain ⟨A', hA', hstep⟩ := macroStep A K hK
    exact ⟨(A', 0, 0, 0, K + 1), ⟨A', K + 1, rfl, by omega⟩, hstep⟩
  · exact ⟨1, 0, rfl, by omega⟩

end Sz23_694_unofficial_303
