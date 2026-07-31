import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #389: [5/6, 392/55, 847/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  0  0
 3  0 -1  2 -1
-1  0  0  1  2
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(D,E) = (0,0,0,D,E)`. From `c₀` the
machine reaches `(0,0,0,9,9)`, and every canonical state satisfies the preserved
invariant `3E ≥ D+6`. One macro `C(D,E) ⊢⁺ C(4D+5, E+3D+4)` carries the orbit forward.
It runs in phases: an `R4` sweep draining `d` into `b`, a single `R5`, then a
`b`-drain of rounds `R2,R1,R1,R1` (each removing `3` from `b`), a short residue-specific
bridge dispatched on `D mod 3`, and finally an interleaved `R2/R3` "grind" that clears
`c` while `b = 0`. During the grind the quantities `J1 = a+5c+d` and `J2 = 2a+5c+e` are
both invariant, so the grind lands exactly on `(0,0,0,J1,J2)`; the potential `2a+e` is
non-decreasing there, guaranteeing the drain never stalls. Since `D` grows like `4D+5`
without bound, the program never halts.

Author: Claude
Tokens used: 161564
-/

namespace Sz23_694_unofficial_389

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+3, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- `R1` repeated `n` times: drains `n` off both `a` and `b`, adding `n` to `c`. -/
theorem r1drain : ∀ n a b c d e, ((a+n, b+n, c, d, e) : Q) [fm]⊢* (a, b, c+n, d, e) := by
  intro n; induction' n with n ih <;> intro a b c d e
  · exists 0
  · step fm
    apply stepStar_trans (ih a b (c+1) d e)
    ring_nf; finish

/-- `R4` sweep: drains `n` off `d` into `b` (when `a = c = 0`). -/
theorem r4drain : ∀ n b e, ((0, b, 0, n, e) : Q) [fm]⊢* (0, b+n, 0, 0, e) := by
  intro n; induction' n with n ih <;> intro b e
  · exists 0
  · step fm
    apply stepStar_trans (ih (b+1) e)
    ring_nf; finish

/-- One `R2` step, generic in `a` (used when `b = 0`). -/
theorem r2step : ∀ a c d e, ((a, 0, c+1, d, e+1) : Q) [fm]⊢ (a+3, 0, c, d+2, e) := by
  intro a c d e; rcases a with _ | a <;> rfl

/-- One `R3` step with `c = 0`. -/
theorem r3step_c0 : ∀ a d e, ((a+1, 0, 0, d, e) : Q) [fm]⊢ (a, 0, 0, d+1, e+2) := by
  intro a d e; rfl

/-- One `R3` step with `e = 0` (generic in `c`). -/
theorem r3step_e0 : ∀ a c d, ((a+1, 0, c, d, 0) : Q) [fm]⊢ (a, 0, c, d+1, 2) := by
  intro a c d; rcases c with _ | c <;> rfl

/-- The `R2/R3` grind drain: from `(a,0,c,d,e)` with `2a+e ≥ 1`, clears `a` and `c`,
preserving `J1 = a+5c+d` and `J2 = 2a+5c+e`. Strong induction on `T = a+4c`. -/
theorem tail : ∀ T a c d e, a + 4*c = T → 2*a + e ≥ 1 →
    ((a, 0, c, d, e) : Q) [fm]⊢* (0, 0, 0, a+5*c+d, 2*a+5*c+e) := by
  intro T; induction' T using Nat.strongRecOn with T ih; intro a c d e hT he
  rcases c with _ | c
  · rcases a with _ | a
    · rw [show (0:ℕ)+5*0+d = d from by ring, show 2*0+5*0+e = e from by ring]; exists 0
    · apply stepStar_trans (step_stepStar (r3step_c0 a d e))
      apply stepStar_trans (ih a (by omega) a 0 (d+1) (e+2) (by ring) (by omega))
      ring_nf; finish
  · rcases e with _ | e
    · rcases a with _ | a
      · exfalso; omega
      · apply stepStar_trans (step_stepStar (r3step_e0 a (c+1) d))
        apply stepStar_trans (ih (a+4*(c+1)) (by omega) a (c+1) (d+1) 2 (by ring) (by omega))
        ring_nf; finish
    · apply stepStar_trans (step_stepStar (r2step a c d e))
      apply stepStar_trans (ih (a+3+4*c) (by omega) (a+3) c (d+2) e (by ring) (by omega))
      ring_nf; finish

/-- The `b`-drain: `k` rounds of `R2,R1,R1,R1`, each removing `3` from `b`. -/
theorem bdrain : ∀ m C d e r, ((0, 3*m + r, C+1, d, e+m) : Q) [fm]⊢* (0, r, C+1+2*m, d+2*m, e) := by
  intro m; induction' m with m ih <;> intro C d e r
  · rw [show 3*0+r = r from by ring]; exists 0
  · rw [show 3*(m+1)+r = (3*m+r)+3 from by ring, show e+(m+1) = (e+m)+1 from by ring]
    step fm
    apply stepStar_trans (r1drain 3 0 (3*m+r) C (d+2) (e+m))
    apply stepStar_trans (ih (C+2) (d+2) e r)
    ring_nf; finish

/-- The canonical→canonical macro (as `⊢*`); `⊢⁺` follows since the endpoints differ. -/
theorem macroStar : ∀ D E, 3*E ≥ D+6 →
    ((0, 0, 0, D, E) : Q) [fm]⊢* (0, 0, 0, 4*D+5, E+3*D+4) := by
  intro D E hDE
  obtain ⟨k, r, hr, hD⟩ : ∃ k r, r < 3 ∧ D = 3*k+r := ⟨D/3, D%3, by omega, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, E = k+2+f := ⟨E-(k+2), by omega⟩
  subst hD; subst hf
  apply stepStar_trans (r4drain (3*k+r) 0 (k+2+f))
  rw [show (0:ℕ)+(3*k+r) = 3*k+r from by ring]
  rw [show k+2+f = (k+1+f)+1 from by ring]
  step fm
  rw [show k+1+f = (f+1)+k from by ring]
  apply stepStar_trans (bdrain k 0 0 (f+1) r)
  interval_cases r
  · apply stepStar_trans (tail _ 0 (0+1+2*k) (0+2*k) (f+1) rfl (by omega))
    ring_nf; finish
  · rw [show (0:ℕ)+1+2*k = 2*k+1 from by ring]
    step fm
    apply stepStar_trans (r1drain 1 2 0 (2*k) ((0+2*k)+2) f)
    apply stepStar_trans (tail _ 2 (2*k+1) ((0+2*k)+2) f rfl (by omega))
    ring_nf; finish
  · rw [show (0:ℕ)+1+2*k = 2*k+1 from by ring]
    step fm
    apply stepStar_trans (r1drain 2 1 0 (2*k) ((0+2*k)+2) f)
    apply stepStar_trans (tail _ 1 (2*k+2) ((0+2*k)+2) f rfl (by omega))
    ring_nf; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 0, 9, 9) : Q))
  · execute fm 11
  · apply progress_nonhalt (P := fun q ↦ ∃ D E, q = ((0, 0, 0, D, E) : Q) ∧ 3*E ≥ D+6)
    · intro q hq
      obtain ⟨D, E, rfl, hDE⟩ := hq
      refine ⟨(0, 0, 0, 4*D+5, E+3*D+4), ⟨4*D+5, E+3*D+4, rfl, by omega⟩, ?_⟩
      exact stepStar_stepPlus (macroStar D E hDE)
        (by intro h; simp only [Prod.mk.injEq] at h; omega)
    · exact ⟨9, 9, rfl, by norm_num⟩

end Sz23_694_unofficial_389
