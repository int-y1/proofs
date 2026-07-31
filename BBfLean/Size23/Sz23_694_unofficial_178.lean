import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #178: [14/15, 9/22, 1625/2, 11/7, 15/13]

Vector representation:
```
 1 -1 -1  1  0  0
-1  2  0  0 -1  0
-1  0  3  0  0  1
 0  0  0 -1  1  0
 0  1  1  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11, f=13`. From `c₀` the
orbit settles into the canonical family `(0, 0, c, d, 0, f)` (only `c`, `d`, `f`
nonzero), with `c` even and `d ≤ c ≤ 2*d`. One macro-step maps
`(c, d, f) ↦ (c + d + 3, 2*d + 1, f + d)`: `d` doubles while `c` grows linearly
relative to `d` and `f` accumulates. Parameterising `c = 2*m`, `d = 2*p+1` the
canonical family is `(0,0,2m,2p+1,0,f+1)` with `p+1 ≤ m ≤ 2p+1`, which is closed
under the macro `(m,p,f) ↦ (m+p+2, 2p+1, f+2p+1)`.

Each macro decomposes into five phases: an `R4` drain moving `d` into `e`, an
`R5,R1` setup, a `[R2,R1,R1]` block loop that consumes all of `c` (the "`c` runs
out first" regime, which is what the reachable orbit always hits), an `R2` drain of
the leftover `e`, and a final interleaved `R3`/`R1` drain that rebuilds `c` and
finishes `d`. Since the invariant `p+1 ≤ m ≤ 2*p+1` is preserved, the orbit grows
without bound and never halts.

Author: Claude Opus 4.8
Tokens used: 136654
-/

namespace Sz23_694_unofficial_178

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e+1, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+3, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c+1, d, e, f⟩
  | _ => none

/-- `R4` drain: with `a = b = 0`, move all of `d` into `e`. -/
theorem R4DRAIN : ∀ D C e f, ((0, 0, C, D, e, f) : Q) [fm]⊢* (0, 0, C, 0, e+D, f) := by
  intro D
  induction D with
  | zero => intro C e f; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro C e f
    step fm
    apply stepStar_trans (ih C (e+1) f)
    rw [show (e+1)+k = e+(k+1) from by ring]
    finish

/-- `R5,R1` setup: inject one `f` to prime the block loop. -/
theorem SETUP : ∀ C e f, ((0, 0, C, 0, e, f+1) : Q) [fm]⊢⁺ (1, 0, C, 1, e, f) := by
  intro C e f
  step fm
  step fm
  finish

/-- The `[R2,R1,R1]` block loop: `n` blocks each remove `2` from `c` and `1` from
`e`, adding `1` to `a` and `2` to `d`. -/
theorem BLOCK : ∀ n a C D E f,
    ((a+1, 0, 2*n+C, D, n+E, f) : Q) [fm]⊢* (a+1+n, 0, C, 2*n+D, E, f) := by
  intro n
  induction n with
  | zero => intro a C D E f; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ k ih =>
    intro a C D E f
    rw [show 2*(k+1)+C = ((2*k+C)+1)+1 from by ring, show (k+1)+E = (k+E)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+1) C (D+2) E f)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show 2*k+(D+2) = 2*(k+1)+D from by ring]
    finish

/-- `R2` drain: with `c = 0`, drain the remaining `e` (`= E`), doubling it into `b`. -/
theorem R2DRAIN : ∀ E a B D f, ((a+E, B, 0, D, E, f) : Q) [fm]⊢* (a, B+2*E, 0, D, 0, f) := by
  intro E
  induction E with
  | zero => intro a B D f; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ k ih =>
    intro a B D f
    rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (B+2) D f)
    rw [show (B+2)+2*k = B+2*(k+1) from by ring]
    finish

/-- `R3` drain: with `b = e = 0`, drain `a` into `c` (each `a` adds `3` to `c`). -/
theorem R3DRAIN : ∀ A C D f, ((A, 0, C, D, 0, f) : Q) [fm]⊢* (0, 0, C+3*A, D, 0, f+A) := by
  intro A
  induction A with
  | zero => intro C D f; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro C D f
    step fm
    apply stepStar_trans (ih (C+3) D (f+1))
    rw [show (C+3)+3*k = C+3*(k+1) from by ring, show (f+1)+k = f+(k+1) from by ring]
    finish

/-- Interleaved `R3`/`R1` drain (`c = e = 0` start): `R3` refills `c`, `R1` consumes
`b`, until `a = b = 0`. Proven by bound induction on `5*A+5*B+C`. -/
theorem DRAIN : ∀ N A B C D f, 5*A+5*B+C ≤ N → (1 ≤ A ∨ B = 0 ∨ 1 ≤ C) →
    ((A, B, C, D, 0, f) : Q) [fm]⊢* (0, 0, C+3*A+2*B, D+B, 0, f+A+B) := by
  intro N
  induction N with
  | zero =>
    intro A B C D f hN _
    have h : A = 0 ∧ B = 0 ∧ C = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Nat.mul_zero, Nat.add_zero]
    finish
  | succ N ih =>
    intro A B C D f hN hH
    rcases B with _ | B'
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact R3DRAIN A C D f
    · rcases C with _ | C'
      · have hA : 1 ≤ A := by rcases hH with h | h | h <;> omega
        obtain ⟨A'', rfl⟩ : ∃ A'', A = A''+1 := ⟨A-1, by omega⟩
        step fm
        apply stepStar_trans (ih A'' (B'+1) 3 D (f+1) (by omega) (by omega))
        rw [show (3:ℕ)+3*A''+2*(B'+1) = 0+3*(A''+1)+2*(B'+1) from by ring,
            show (f+1)+A''+(B'+1) = f+(A''+1)+(B'+1) from by ring]
        finish
      · step fm
        apply stepStar_trans (ih (A+1) B' C' (D+1) f (by omega) (by omega))
        rw [show C'+3*(A+1)+2*B' = (C'+1)+3*A+2*(B'+1) from by ring,
            show (D+1)+B' = D+(B'+1) from by ring,
            show f+(A+1)+B' = f+A+(B'+1) from by ring]
        finish

/-- The "`c` runs out first" body: block loop, `R2` drain, then the interleaved
`R3`/`R1` drain. -/
theorem regimeC : ∀ m E af f, 1+m = af+E → 1 ≤ af →
    ((1, 0, 2*m, 1, m+E, f) : Q) [fm]⊢*
      (0, 0, 3*af+2*(2*E), (2*m+1)+2*E, 0, f+af+2*E) := by
  intro m E af f haf haf1
  apply stepStar_trans (BLOCK m 0 0 1 E f)
  rw [show (0+1+m:ℕ) = af+E from by omega]
  apply stepStar_trans (R2DRAIN E af 0 (2*m+1) f)
  rw [show (0+2*E:ℕ) = 2*E from by ring]
  apply stepStar_trans (DRAIN (5*af+5*(2*E)+0) af (2*E) 0 (2*m+1) f (by omega) (by omega))
  rw [show (0:ℕ)+3*af+2*(2*E) = 3*af+2*(2*E) from by ring]
  finish

/-- Canonical→canonical macro: `(m,p,f) ↦ (m+p+2, 2p+1, f+2p+1)`. -/
theorem macroStep : ∀ m p f, p+1 ≤ m → m ≤ 2*p+1 →
    ((0, 0, 2*m, 2*p+1, 0, f+1) : Q) [fm]⊢⁺
      (0, 0, 2*(m+p+2), 2*(2*p+1)+1, 0, (f+2*p+1)+1) := by
  intro m p f h1 h2
  obtain ⟨E, hE⟩ : ∃ E, 2*p+1 = m+E := ⟨2*p+1-m, by omega⟩
  obtain ⟨af, haf⟩ : ∃ af, 1+m = af+E := ⟨1+m-E, by omega⟩
  apply stepStar_stepPlus_stepPlus (R4DRAIN (2*p+1) (2*m) 0 (f+1))
  rw [show (0:ℕ)+(2*p+1) = 2*p+1 from by ring]
  apply stepPlus_stepStar_stepPlus (SETUP (2*m) (2*p+1) f)
  rw [hE]
  apply stepStar_trans (regimeC m E af f haf (by omega))
  rw [show 3*af+2*(2*E) = 2*(m+p+2) from by omega,
      show (2*m+1)+2*E = 2*(m+E)+1 from by omega,
      show f+af+2*E = (f+2*p+1)+1 from by omega]
  finish

/-- Invariant: canonical `(0,0,2m,2p+1,0,f+1)` with `p+1 ≤ m ≤ 2p+1`. -/
def P (q : Q) : Prop := ∃ m p f, q = ((0, 0, 2*m, 2*p+1, 0, f+1) : Q) ∧ p+1 ≤ m ∧ m ≤ 2*p+1

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨m, p, f, rfl, h1, h2⟩ := hq
  exact ⟨(0, 0, 2*(m+p+2), 2*(2*p+1)+1, 0, (f+2*p+1)+1),
    ⟨m+p+2, 2*p+1, f+2*p+1, rfl, by omega, by omega⟩, macroStep m p f h1 h2⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 26, 15, 0, 12) : Q)) (by execute fm 68)
  exact progress_nonhalt P progress ⟨13, 7, 11, rfl, by omega, by omega⟩

end Sz23_694_unofficial_178
