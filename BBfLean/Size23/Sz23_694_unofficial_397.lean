import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #397: [5/6, 44/35, 41503/2, 3/11, 5/7]

Vector representation:
```
-1 -1  1  0  0
 2  0 -1 -1  1
-1  0  0  3  2
 0  1  0  0 -1
 0  0  1 -1  0
```

This Fractran program doesn't halt.

The reachable orbit funnels into the canonical family `C(g,h) = (0,0,0, g+4+h, 2·g+4+h)`
(states with `a = b = c = 0`), and each macro-step maps `(d,e) ↦ (d+2·e+4, 3·e+5)`, i.e.
`C(g,h) ⊢⁺ C(g+1, 4·g+3·h+11)`. Since `d` and `e` grow without bound the machine runs
forever. Each macro-step decomposes into: (P1) an `R4` chain draining all of `e` into `b`;
(P2) a single `R5` seeding `c = 1`; (P3) an `R2,R1,R1` zigzag ("`zig`") that trades two `b`
for one `c`, one `e` and one consumed `d` per round; then a parity-dependent finish. When
`e` is even the zig lands on `b = 0` directly; when `e` is odd a leftover `R2,R1` clears the
final `b`. The remainder is a combined `R2/R3` drain of `a` and `c`, proven by strong
induction on the measure `a + 3·c` (which decreases by one on every micro-step), ending on
the next canonical state. Note the priority of `R1` over `R2` (opposite to the matrix-similar
#254) is what forces the `R2,R1,R1` zigzag and the parity split.

Author: Claude
Tokens used: 111824
-/

namespace Sz23_694_unofficial_397

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase P1 (`R4` chain): with `a = c = 0`, all of `e` moves into `b`. -/
theorem r4chain : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b + e, 0, d, 0⟩ := by
  intro e
  induction e with
  | zero => intro b d; simp only [Nat.add_zero]; finish
  | succ e ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b + 1) d)
    rw [show b + (e + 1) = (b + 1) + e from by ring]; finish

/-- Phase P3 (`R2,R1,R1` zigzag): each round trades two `b` for one `c`, one `e`, and one
consumed `d`. -/
theorem zig : ∀ k b c d e, (⟨0, b + 2 * k, c + 1, d + k, e⟩ : Q) [fm]⊢* ⟨0, b, c + 1 + k, d, e + k⟩ := by
  intro k
  induction k with
  | zero => intro b c d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro b c d e
    rw [show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring,
        show d + (k + 1) = (d + k) + 1 from by ring,
        show c + 1 + (k + 1) = (c + 1) + 1 + k from by ring,
        show e + (k + 1) = (e + 1) + k from by ring]
    step fm; step fm; step fm
    exact ih b (c + 1) d (e + 1)

/-- Odd-parity leftover (`R2,R1`): clears the final `b = 1`. -/
theorem twostep : ∀ c d e, (⟨0, 1, c + 1, d + 1, e⟩ : Q) [fm]⊢* ⟨1, 0, c + 1, d, e + 1⟩ := by
  intro c d e; step fm; step fm; finish

/-- Pure `R3` drain (the `c = 0` base of the combined drain): drains `a`, growing `d` and `e`. -/
theorem r3drain : ∀ a d e, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 3 * a, e + 2 * a⟩ := by
  intro a
  induction a with
  | zero => intro d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ a ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 3) (e + 2))
    rw [show d + 3 * (a + 1) = (d + 3) + 3 * a from by ring,
        show e + 2 * (a + 1) = (e + 2) + 2 * a from by ring]; finish

/-- Combined drain (`R2` while `c,d ≥ 1`, else `R3`): drains `a` and `c` into `d` and `e`.
Proven by strong induction on the measure `a + 3·c`, which decreases by one per micro-step.
The precondition `(1 ≤ a ∨ c = 0 ∨ 1 ≤ d)` (never stranded) is preserved by every step. -/
theorem drain : ∀ n a c d e, a + 3 * c = n → (1 ≤ a ∨ c = 0 ∨ 1 ≤ d) →
    (⟨a, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 3 * a + 5 * c, e + 2 * a + 5 * c⟩ := by
  intro n
  induction' n using Nat.strongRecOn with n ih
  intro a c d e hn hpre
  rcases c with _ | c'
  · rw [show d + 3 * a + 5 * 0 = d + 3 * a from by ring,
        show e + 2 * a + 5 * 0 = e + 2 * a from by ring]
    exact r3drain a d e
  · rcases d with _ | d'
    · rcases a with _ | a'
      · exfalso; rcases hpre with h | h | h <;> omega
      · step fm
        apply stepStar_trans
          (ih (a' + 3 * (c' + 1)) (by omega) a' (c' + 1) 3 (e + 2) rfl (by omega))
        rw [show 0 + 3 * (a' + 1) + 5 * (c' + 1) = 3 + 3 * a' + 5 * (c' + 1) from by ring,
            show e + 2 * (a' + 1) + 5 * (c' + 1) = (e + 2) + 2 * a' + 5 * (c' + 1) from by ring]
        finish
    · step fm
      apply stepStar_trans
        (ih (a + 2 + 3 * c') (by omega) (a + 2) c' d' (e + 1) rfl (by omega))
      rw [show (d' + 1) + 3 * a + 5 * (c' + 1) = d' + 3 * (a + 2) + 5 * c' from by ring,
          show e + 2 * a + 5 * (c' + 1) = (e + 1) + 2 * (a + 2) + 5 * c' from by ring]
      finish

/-- The canonical macro-step: `C(g,h) ⊢⁺ C(g+1, 4·g+3·h+11)`. -/
theorem main_trans (g h : ℕ) :
    (⟨0, 0, 0, g + 4 + h, 2 * g + 4 + h⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 5 * g + 3 * h + 16, 6 * g + 3 * h + 17⟩ := by
  rcases Nat.even_or_odd' h with ⟨t, rfl | rfl⟩
  · -- h = 2 * t (e even)
    rw [show 5 * g + 3 * (2 * t) + 16 = 5 * g + 6 * t + 16 from by ring,
        show 6 * g + 3 * (2 * t) + 17 = 6 * g + 6 * t + 17 from by ring]
    have hP1 : (⟨0, 0, 0, g + 4 + 2 * t, 2 * g + 4 + 2 * t⟩ : Q) [fm]⊢*
        ⟨0, 2 * g + 4 + 2 * t, 0, g + 4 + 2 * t, 0⟩ := by
      have h1 := r4chain (2 * g + 4 + 2 * t) 0 (g + 4 + 2 * t)
      rw [show (0 : ℕ) + (2 * g + 4 + 2 * t) = 2 * g + 4 + 2 * t from by ring] at h1
      exact h1
    apply stepStar_stepPlus_stepPlus hP1
    rw [show g + 4 + 2 * t = (g + 3 + 2 * t) + 1 from by ring]
    step fm
    have hz := zig (g + 2 + t) 0 0 (1 + t) 0
    rw [show (0 : ℕ) + 2 * (g + 2 + t) = 2 * g + 4 + 2 * t from by ring,
        show (1 + t) + (g + 2 + t) = g + 3 + 2 * t from by ring] at hz
    apply stepStar_trans hz
    have hd := drain (3 * (0 + 1 + (g + 2 + t))) 0 (0 + 1 + (g + 2 + t)) (1 + t)
      (0 + (g + 2 + t)) (by ring) (by omega)
    rw [show (1 + t) + 3 * 0 + 5 * (0 + 1 + (g + 2 + t)) = 5 * g + 6 * t + 16 from by ring,
        show (0 + (g + 2 + t)) + 2 * 0 + 5 * (0 + 1 + (g + 2 + t)) = 6 * g + 6 * t + 17 from by ring] at hd
    exact hd
  · -- h = 2 * t + 1 (e odd)
    rw [show g + 4 + (2 * t + 1) = g + 5 + 2 * t from by ring,
        show 2 * g + 4 + (2 * t + 1) = 2 * g + 5 + 2 * t from by ring,
        show 5 * g + 3 * (2 * t + 1) + 16 = 5 * g + 6 * t + 19 from by ring,
        show 6 * g + 3 * (2 * t + 1) + 17 = 6 * g + 6 * t + 20 from by ring]
    have hP1 : (⟨0, 0, 0, g + 5 + 2 * t, 2 * g + 5 + 2 * t⟩ : Q) [fm]⊢*
        ⟨0, 2 * g + 5 + 2 * t, 0, g + 5 + 2 * t, 0⟩ := by
      have h1 := r4chain (2 * g + 5 + 2 * t) 0 (g + 5 + 2 * t)
      rw [show (0 : ℕ) + (2 * g + 5 + 2 * t) = 2 * g + 5 + 2 * t from by ring] at h1
      exact h1
    apply stepStar_stepPlus_stepPlus hP1
    rw [show g + 5 + 2 * t = (g + 4 + 2 * t) + 1 from by ring]
    step fm
    have hz := zig (g + 2 + t) 1 0 (2 + t) 0
    rw [show 1 + 2 * (g + 2 + t) = 2 * g + 5 + 2 * t from by ring,
        show (2 + t) + (g + 2 + t) = g + 4 + 2 * t from by ring] at hz
    apply stepStar_trans hz
    rw [show (0 : ℕ) + 1 + (g + 2 + t) = g + 3 + t from by ring,
        show (0 : ℕ) + (g + 2 + t) = g + 2 + t from by ring]
    have hts := twostep (g + 2 + t) (1 + t) (g + 2 + t)
    rw [show (g + 2 + t) + 1 = g + 3 + t from by ring,
        show (1 + t) + 1 = 2 + t from by ring] at hts
    apply stepStar_trans hts
    have hd := drain (1 + 3 * (g + 3 + t)) 1 (g + 3 + t) (1 + t) (g + 3 + t)
      (by ring) (by omega)
    rw [show (1 + t) + 3 * 1 + 5 * (g + 3 + t) = 5 * g + 6 * t + 19 from by ring,
        show (g + 3 + t) + 2 * 1 + 5 * (g + 3 + t) = 6 * g + 6 * t + 20 from by ring] at hd
    exact hd

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 11, 11⟩ : Q)) (by execute fm 13)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨0, 0, 0, p.1 + 4 + p.2, 2 * p.1 + 4 + p.2⟩ : Q)) (0, 7)
  rintro ⟨g, h⟩
  refine ⟨(g + 1, 4 * g + 3 * h + 11), ?_⟩
  show (⟨0, 0, 0, g + 4 + h, 2 * g + 4 + h⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, (g + 1) + 4 + (4 * g + 3 * h + 11), 2 * (g + 1) + 4 + (4 * g + 3 * h + 11)⟩
  rw [show (g + 1) + 4 + (4 * g + 3 * h + 11) = 5 * g + 3 * h + 16 from by ring,
      show 2 * (g + 1) + 4 + (4 * g + 3 * h + 11) = 6 * g + 3 * h + 17 from by ring]
  exact main_trans g h

end Sz23_694_unofficial_397
