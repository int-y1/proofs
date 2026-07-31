import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #641: [9/20, 55/21, 88/3, 7/11, 3/2]

Vector representation:
```
-2  2 -1  0  0
 0 -1  1 -1  1
 3 -1  0  0  1
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `Cf(m,f) = (f+2m+3, 0, 0, 0, 2m+1)`, i.e.
states `(a, 0, 0, 0, e)` with `e = 2m+1` odd and `a = f+2m+3` (invariant `f ≤ 2m+1`). Each
canonical state runs four phases: an `R4` transfer draining the counter `e` into `d`
`(a,0,0,0,e) ⊢* (a,0,0,e,0)`, one `R5` opening, an interleaved `R2,R1` super-round drain
that peels `2` off `a` and `1` off `d` per round while `a ≥ 2`, a pure-`R2` tail that
converts the remaining `d` into `c` once `a ≤ 1`, and a combined `R1`/`R3` drain of `c` and
`b` (measure `4b+8c+a` strictly decreasing) that lands exactly on the next canonical state.
The totals are forced by the two conserved quantities `M = a+b-3d-2e` and `Φ = e+b+2c+2d`
(both invariant under `R1,R2,R3`), giving `A = a+3b+4c+d` and `E = e+b+2c+2d` at the drain's
end. Machine #641 is the register relabel `c ↔ d` of the proven cluster member #568, but the
two leading fractions swap priority, so the macro dynamics genuinely differ and the phase
lemmas are re-derived here. The induced map is the clean doubling odometer
`(m,f) ↦ (2m+1, f+1)`, so `e = 2^k-1` grows without bound and the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 156785
-/

namespace Sz23_694_unofficial_641

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+2, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+3, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase 1 (`R4`): transfer the counter register `e` into `d`. -/
theorem r4chain : ∀ e a d, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d + e, 0⟩ := by
  intro e
  induction e with
  | zero => intro a d; rw [show d + 0 = d from by ring]; finish
  | succ e ih =>
    intro a d
    step fm
    have h := ih a (d + 1)
    rw [show d + (e + 1) = (d + 1) + e from by ring]
    exact h

/-- Phase 2 (`R2,R1` super-rounds): `j` rounds peel `2` off `a` and `1` off `d`, feed `b`,`e`. -/
theorem headA : ∀ j a b d e,
    (⟨a + 2 * j, b + 1, 0, d + j, e⟩ : Q) [fm]⊢* ⟨a, b + 1 + j, 0, d, e + j⟩ := by
  intro j
  induction j with
  | zero =>
    intro a b d e
    rw [show a + 2 * 0 = a from by ring, show d + 0 = d from by ring,
        show b + 1 + 0 = b + 1 from by ring, show e + 0 = e from by ring]
    finish
  | succ j ih =>
    intro a b d e
    rw [show a + 2 * (j + 1) = (a + 2 * j) + 2 from by ring,
        show d + (j + 1) = (d + j) + 1 from by ring]
    step fm
    step fm
    have h := ih a (b + 1) d (e + 1)
    rw [show b + 2 = (b + 1) + 1 from by ring, show b + 1 + (j + 1) = (b + 1) + 1 + j from by ring,
        show e + (j + 1) = (e + 1) + j from by ring]
    exact h

/-- Phase 3 (pure `R2` tail): once `a ≤ 1` the remaining `d` is poured into `c`. -/
theorem headB : ∀ d a b c e, a ≤ 1 →
    (⟨a, b + d, c, d, e⟩ : Q) [fm]⊢* ⟨a, b, c + d, 0, e + d⟩ := by
  intro d
  induction d with
  | zero =>
    intro a b c e _
    rw [show b + 0 = b from by ring, show c + 0 = c from by ring, show e + 0 = e from by ring]
    finish
  | succ d ih =>
    intro a b c e ha
    have s1 : (⟨a, b + (d + 1), c, d + 1, e⟩ : Q) [fm]⊢* ⟨a, b + d, c + 1, d, e + 1⟩ := by
      rw [show b + (d + 1) = (b + d) + 1 from by ring]
      interval_cases a <;> (step fm; finish)
    apply stepStar_trans s1
    have h := ih a b (c + 1) (e + 1) ha
    rw [show c + (d + 1) = (c + 1) + d from by ring, show e + (d + 1) = (e + 1) + d from by ring]
    exact h

/-- `R3` chain: drain `b` into `a` and `e` when `c = d = 0`. -/
theorem r3chain : ∀ b a e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 3 * b, 0, 0, 0, e + b⟩ := by
  intro b
  induction b with
  | zero => intro a e; rw [show a + 3 * 0 = a from by ring, show e + 0 = e from by ring]; finish
  | succ b ih =>
    intro a e
    step fm
    have h := ih (a + 3) (e + 1)
    rw [show a + 3 * (b + 1) = (a + 3) + 3 * b from by ring,
        show e + (b + 1) = (e + 1) + b from by ring]
    exact h

/-- Phase 4 (combined `R1`/`R3` drain): measure `4b+8c+a` strictly decreases; lands on the
next canonical state with `A = a+3b+4c`, `E = e+b+2c` (here `d = 0`). -/
theorem tail : ∀ N a b c e, 4 * b + 8 * c + a = N → (a ≥ 2 ∨ b ≥ 1) →
    (⟨a, b, c, 0, e⟩ : Q) [fm]⊢* ⟨a + 3 * b + 4 * c, 0, 0, 0, e + b + 2 * c⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b c e hN hLive
  rcases c with _ | c'
  · rw [show a + 3 * b + 4 * 0 = a + 3 * b from by ring, show e + b + 2 * 0 = e + b from by ring]
    exact r3chain b a e
  · rcases Nat.lt_or_ge a 2 with ha | ha
    · have hb : b ≥ 1 := by omega
      rcases b with _ | b'
      · omega
      · have s1 : (⟨a, b' + 1, c' + 1, 0, e⟩ : Q) [fm]⊢* ⟨a + 3, b', c' + 1, 0, e + 1⟩ := by
          interval_cases a <;> (step fm; finish)
        apply stepStar_trans s1
        have h := ih (4 * b' + 8 * (c' + 1) + (a + 3)) (by omega) (a + 3) b' (c' + 1) (e + 1)
          rfl (by omega)
        rw [show a + 3 * (b' + 1) + 4 * (c' + 1) = (a + 3) + 3 * b' + 4 * (c' + 1) from by ring,
            show e + (b' + 1) + 2 * (c' + 1) = (e + 1) + b' + 2 * (c' + 1) from by ring]
        exact h
    · rcases a with _ | _ | a''
      · omega
      · omega
      · have s1 : (⟨a'' + 2, b, c' + 1, 0, e⟩ : Q) [fm]⊢* ⟨a'', b + 2, c', 0, e⟩ := by
          step fm; finish
        apply stepStar_trans s1
        have h := ih (4 * (b + 2) + 8 * c' + a'') (by omega) a'' (b + 2) c' e rfl (by omega)
        rw [show (a'' + 2) + 3 * b + 4 * (c' + 1) = a'' + 3 * (b + 2) + 4 * c' from by ring,
            show e + b + 2 * (c' + 1) = e + (b + 2) + 2 * c' from by ring]
        exact h

/-- The doubling macro `Cf(m,f) ⊢⁺ Cf(2m+1, f+1)` for canonical states with `f ≤ 2m+1`. -/
theorem main_trans (m f : ℕ) (hf : f ≤ 2 * m + 1) :
    (⟨f + 2 * m + 3, 0, 0, 0, 2 * m + 1⟩ : Q) [fm]⊢⁺ ⟨f + 4 * m + 6, 0, 0, 0, 4 * m + 3⟩ := by
  -- reduce to a single lemma over parity `r` and split `m = g + p`
  have core : ∀ (r g p : ℕ), r ≤ 1 →
      (⟨4 * g + 2 * p + r + 3, 0, 0, 0, 2 * g + 2 * p + 1⟩ : Q) [fm]⊢⁺
        ⟨6 * g + 4 * p + r + 6, 0, 0, 0, 4 * g + 4 * p + 3⟩ := by
    intro r g p hr
    have hA := r4chain (2 * g + 2 * p + 1) (4 * g + 2 * p + r + 3) 0
    rw [show (0 : ℕ) + (2 * g + 2 * p + 1) = 2 * g + 2 * p + 1 from by ring] at hA
    apply stepStar_stepPlus_stepPlus hA
    rw [show 4 * g + 2 * p + r + 3 = (4 * g + 2 * p + r + 2) + 1 from by ring]
    step fm
    have hB := headA (2 * g + p + 1) r 0 p 0
    rw [show r + 2 * (2 * g + p + 1) = (4 * g + 2 * p + r + 2) from by ring,
        show p + (2 * g + p + 1) = 2 * g + 2 * p + 1 from by ring,
        show (0 : ℕ) + (2 * g + p + 1) = 2 * g + p + 1 from by ring] at hB
    apply stepStar_trans hB
    have hC := headB p r (2 * g + 2) 0 (2 * g + p + 1) hr
    rw [show (2 * g + 2) + p = 0 + 1 + (2 * g + p + 1) from by ring,
        show (2 * g + p + 1) + p = 2 * g + 2 * p + 1 from by ring,
        show (0 : ℕ) + p = p from by ring] at hC
    apply stepStar_trans hC
    have hD := tail (4 * (2 * g + 2) + 8 * p + r) r (2 * g + 2) p (2 * g + 2 * p + 1) rfl
      (by omega)
    rw [show r + 3 * (2 * g + 2) + 4 * p = 6 * g + 4 * p + r + 6 from by ring,
        show (2 * g + 2 * p + 1) + (2 * g + 2) + 2 * p = 4 * g + 4 * p + 3 from by ring] at hD
    exact hD
  rcases Nat.even_or_odd f with ⟨g, hg⟩ | ⟨g, hg⟩
  · -- f = g + g = 2g, r = 0
    obtain ⟨p, rfl⟩ : ∃ p, m = g + p := ⟨m - g, by omega⟩
    have h := core 0 g p (by omega)
    rw [show 4 * g + 2 * p + 0 + 3 = f + 2 * (g + p) + 3 from by rw [hg]; ring,
        show 2 * g + 2 * p + 1 = 2 * (g + p) + 1 from by ring,
        show 6 * g + 4 * p + 0 + 6 = f + 4 * (g + p) + 6 from by rw [hg]; ring,
        show 4 * g + 4 * p + 3 = 4 * (g + p) + 3 from by ring] at h
    exact h
  · -- f = 2g + 1, r = 1
    obtain ⟨p, rfl⟩ : ∃ p, m = g + p := ⟨m - g, by omega⟩
    have h := core 1 g p (by omega)
    rw [show 4 * g + 2 * p + 1 + 3 = f + 2 * (g + p) + 3 from by rw [hg]; ring,
        show 2 * g + 2 * p + 1 = 2 * (g + p) + 1 from by ring,
        show 6 * g + 4 * p + 1 + 6 = f + 4 * (g + p) + 6 from by rw [hg]; ring,
        show 4 * g + 4 * p + 3 = 4 * (g + p) + 3 from by ring] at h
    exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨3, 0, 0, 0, 1⟩) (by execute fm 2)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ m f, f ≤ 2 * m + 1 ∧ q = ⟨f + 2 * m + 3, 0, 0, 0, 2 * m + 1⟩)
  · intro c hc
    obtain ⟨m, f, hf, rfl⟩ := hc
    refine ⟨⟨f + 4 * m + 6, 0, 0, 0, 4 * m + 3⟩, ⟨2 * m + 1, f + 1, by omega, ?_⟩, main_trans m f hf⟩
    rw [show (f + 1) + 2 * (2 * m + 1) + 3 = f + 4 * m + 6 from by ring,
        show 2 * (2 * m + 1) + 1 = 4 * m + 3 from by ring]
  · exact ⟨0, 0, by omega, rfl⟩

end Sz23_694_unofficial_641
