import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #569: [77/15, 9/91, 250/7, 13/11, 15/2]

Vector representation:
```
 0 -1 -1  1  1  0
 0  2  0 -1  0 -1
 1  0  3 -1  0  0
 0  0  0  0 -1  1
-1  1  1  0  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11, f=13`. From `c₀` the
orbit settles into the canonical family `(a, 0, c, 0, e, 0)` (only `a`, `c`, `e`
nonzero), which is closed under a single macro-step mapping
`(a, c, e) ↦ (a + e, c + e + 3, 2*e + 1)`: `e` doubles while `a` and `c` grow
linearly relative to `e`. Parameterising `a = A+1`, `e = 2*p+1`, `c = 2*p+1+2*h`
with `h ≤ p`, the family `(A+1, 0, 2*p+1+2*h, 0, 2*p+1, 0)` is closed under the macro
`(A, p, h) ↦ (A+2*p+1, 2*p+1, h+1)`.

Each macro decomposes into six phases: an `R4` drain moving `e` into `f`, an
`R5,R1` setup, an `[R2,R1,R1]` block loop consuming `c` down to `1` while injecting
`f` into `d`/`e`, a short `R2,R1` step clearing the last unit of `c`, an `R2` drain
of the remaining `f`, and a final interleaved `R3`/`R1` drain that rebuilds `c` and
finishes `d`. Since the invariant `h ≤ p` is preserved (`h+1 ≤ 2*p+1`), the orbit
grows without bound and never halts. This machine is a register-relabelling
(`a→d, b→b, c→c, d→e, e→f, f→a`) of the proven cluster member #178, but its own
orbit lands in the odd-`c` regime, so the macro is re-derived on the wider domain
`c ≥ e`.

Author: Claude
Tokens used: 152779
-/

namespace Sz23_694_unofficial_569

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e+1, f⟩
  | ⟨a, b, c, d+1, e, f+1⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a+1, b, c+3, d, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d, e, f+1⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c+1, d, e, f⟩
  | _ => none

/-- `R4` drain: with `b = d = 0`, move all of `e` into `f`. -/
theorem efDrain : ∀ E a c f, ((a, 0, c, 0, E, f) : Q) [fm]⊢* (a, 0, c, 0, 0, f+E) := by
  intro E
  induction E with
  | zero => intro a c f; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro a c f
    step fm
    apply stepStar_trans (ih a c (f+1))
    rw [show (f+1)+k = f+(k+1) from by ring]
    finish

/-- `R5,R1` setup: inject one `a` to prime the block loop. -/
theorem setup : ∀ a c f, ((a+1, 0, c, 0, 0, f) : Q) [fm]⊢⁺ (a, 0, c, 1, 1, f) := by
  intro a c f
  step fm
  step fm
  finish

/-- The `[R2,R1,R1]` block loop: `n` blocks each remove `2` from `c` and `1` from
`f`, adding `1` to `d` and `2` to `e`. -/
theorem block : ∀ n a c d E g,
    ((a, 0, 2*n+c, d+1, E, n+g) : Q) [fm]⊢* (a, 0, c, d+1+n, E+2*n, g) := by
  intro n
  induction n with
  | zero => intro a c d E g; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ k ih =>
    intro a c d E g
    rw [show 2*(k+1)+c = ((2*k+c)+1)+1 from by ring, show (k+1)+g = (k+g)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih a c (d+1) ((E+1)+1) g)
    rw [show (d+1)+1+k = d+1+(k+1) from by ring, show ((E+1)+1)+2*k = E+2*(k+1) from by ring]
    finish

/-- `R2,R1` clear: with `c = 1`, consume the last unit of `c` (one `R2` then one
`R1`), leaving `c = 0`. -/
theorem ph4 : ∀ a d De F, ((a, 0, 1, d+1, De, F+1) : Q) [fm]⊢* (a, 1, 0, d+1, De+1, F) := by
  intro a d De F
  step fm
  step fm
  finish

/-- `R2` drain: with `c = 0`, drain the remaining `f` (`= E`), doubling it into `b`. -/
theorem r2drain : ∀ E a B d De, ((a, B, 0, d+E, De, E) : Q) [fm]⊢* (a, B+2*E, 0, d, De, 0) := by
  intro E
  induction E with
  | zero => intro a B d De; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ k ih =>
    intro a B d De
    rw [show d+(k+1) = (d+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (B+2) d De)
    rw [show (B+2)+2*k = B+2*(k+1) from by ring]
    finish

/-- `R3` drain: with `b = f = 0`, drain `d` into `a` and `c` (each `d` adds `3` to
`c` and `1` to `a`). -/
theorem r3drain : ∀ A a c De, ((a, 0, c, A, De, 0) : Q) [fm]⊢* (a+A, 0, c+3*A, 0, De, 0) := by
  intro A
  induction A with
  | zero => intro a c De; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ k ih =>
    intro a c De
    step fm
    apply stepStar_trans (ih (a+1) (c+3) De)
    rw [show (a+1)+k = a+(k+1) from by ring, show (c+3)+3*k = c+3*(k+1) from by ring]
    finish

/-- Interleaved `R3`/`R1` drain (`f = 0` start): `R1` consumes `b`, `R3` refills `c`,
until `b = d = 0`. Proven by bound induction on `5*A+5*B+c`. -/
theorem drain : ∀ N A B c a De, 5*A+5*B+c ≤ N → (1 ≤ A ∨ B = 0 ∨ 1 ≤ c) →
    ((a, B, c, A, De, 0) : Q) [fm]⊢* (a+A+B, 0, c+3*A+2*B, 0, De+B, 0) := by
  intro N
  induction N with
  | zero =>
    intro A B c a De hN _
    have h : A = 0 ∧ B = 0 ∧ c = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Nat.mul_zero, Nat.add_zero]
    finish
  | succ N ih =>
    intro A B c a De hN hH
    rcases B with _ | B'
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact r3drain A a c De
    · rcases c with _ | c'
      · have hA : 1 ≤ A := by rcases hH with h | h | h <;> omega
        obtain ⟨A'', rfl⟩ : ∃ A'', A = A''+1 := ⟨A-1, by omega⟩
        step fm
        apply stepStar_trans (ih A'' (B'+1) 3 (a+1) De (by omega) (by omega))
        rw [show (a+1)+A''+(B'+1) = a+(A''+1)+(B'+1) from by ring,
            show (3:ℕ)+3*A''+2*(B'+1) = 0+3*(A''+1)+2*(B'+1) from by ring]
        finish
      · step fm
        apply stepStar_trans (ih (A+1) B' c' a (De+1) (by omega) (by omega))
        rw [show a+(A+1)+B' = a+A+(B'+1) from by ring,
            show c'+3*(A+1)+2*B' = (c'+1)+3*A+2*(B'+1) from by ring,
            show (De+1)+B' = De+(B'+1) from by ring]
        finish

/-- Canonical→canonical macro: `(A,p,h) ↦ (A+2*p+1, 2*p+1, h+1)`. -/
theorem macroStep : ∀ a p h, h ≤ p →
    ((a+1, 0, 2*p+1+2*h, 0, 2*p+1, 0) : Q) [fm]⊢⁺
      (((a+2*p+1)+1), 0, 2*(2*p+1)+1+2*(h+1), 0, 2*(2*p+1)+1, 0) := by
  intro a p h hhp
  obtain ⟨E, hE⟩ : ∃ E, p = h + E := ⟨p-h, by omega⟩
  apply stepStar_stepPlus_stepPlus (efDrain (2*p+1) (a+1) (2*p+1+2*h) 0)
  rw [show (0:ℕ)+(2*p+1) = 2*p+1 from by ring]
  apply stepPlus_stepStar_stepPlus (setup a (2*p+1+2*h) (2*p+1))
  rw [show (2*p+1+2*h:ℕ) = 2*(p+h)+1 from by ring]
  nth_rewrite 1 [show (2*p+1:ℕ) = (p+h)+(E+1) from by omega]
  apply stepStar_trans (block (p+h) a 1 0 1 (E+1))
  rw [show (0:ℕ)+1+(p+h) = (p+h)+1 from by ring]
  apply stepStar_trans (ph4 a (p+h) (1+2*(p+h)) E)
  rw [show (p+h)+1 = (2*h+1)+E from by omega]
  apply stepStar_trans (r2drain E a 1 (2*h+1) ((1+2*(p+h))+1))
  apply stepStar_trans
    (drain (5*(2*h+1)+5*(1+2*E)) (2*h+1) (1+2*E) 0 a ((1+2*(p+h))+1) (by omega) (by omega))
  rw [show a+(2*h+1)+(1+2*E) = (a+2*p+1)+1 from by omega,
      show 0+3*(2*h+1)+2*(1+2*E) = 2*(2*p+1)+1+2*(h+1) from by omega,
      show ((1+2*(p+h))+1)+(1+2*E) = 2*(2*p+1)+1 from by omega]
  finish

/-- Invariant: canonical `(A+1, 0, 2*p+1+2*h, 0, 2*p+1, 0)` with `h ≤ p`. -/
def P (q : Q) : Prop := ∃ a p h, q = ((a+1, 0, 2*p+1+2*h, 0, 2*p+1, 0) : Q) ∧ h ≤ p

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨a, p, h, rfl, hhp⟩ := hq
  exact ⟨_, ⟨a+2*p+1, 2*p+1, h+1, rfl, by omega⟩, macroStep a p h hhp⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((5, 0, 13, 0, 7, 0) : Q)) (by execute fm 29)
  exact progress_nonhalt P progress ⟨4, 3, 3, rfl, by omega⟩

end Sz23_694_unofficial_569
