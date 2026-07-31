import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #186: [14/15, 9/22, 625/2, 11/7, 3/25]

Vector representation:
```
 1 -1 -1  1  0
-1  2  0  0 -1
-1  0  4  0  0
 0  0  0 -1  1
 0  1 -2  0  0
```

This Fractran program doesn't halt. The registers correspond to primes
`a=2, b=3, c=5, d=7, e=11`. From `c₀` the orbit reaches the canonical family
`(0,0,c,d,0)` (only `c` and `d` nonzero) with `d + 3 ≤ c`, and one macro-step maps
`(c,d) ↦ (c + 2d + 1, 2d + 1)`. The `d` register doubles (`d ↦ 2d+1`), so the orbit
grows without bound. Each round drains `d` into `e` (rule R4), opens with `R5` then
one `R1`, then runs interleaved `R2,R1,R1` blocks (each moving `-2` from `c`, `+2` to
`d`, `-1` from `e`, `+1` to `a`) until either `e` runs out (regime E, `c ≥ 2d+3`) or
`c` runs out (regime C, `c ≤ 2d+2`). In regime E the leftover `a` is flushed into `c`
by `R3` (each `a` adds `4`). In regime C the leftover `e` is first banked into `b` by
`R2`, then `a` and `b` are drained into `c` and `d` by a combined `R3`/`R1` flush;
when `c` is even a single extra `R1` first consumes the residual `c = 1`. All regimes
land on `(0,0,c+2d+1,2d+1,0)`. The gap `c - d` satisfies `c' - d' = c`, so `d + 3 ≤ c`
is preserved (`c' ≥ 3` since `c ≥ 3`) and the family is closed. The bound `d + 3 ≤ c`
is exactly the non-halting region: for `d > c - 3` the fuel register runs out early and
the machine actually halts. Only the first canonical state `(8,3)` needs a 12-step
bootstrap.

Author: Claude Code (Opus 4.8)
Tokens used: 159851
-/

namespace Sz23_694_unofficial_186

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+4, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+2, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Phase A: drain register `d` into register `e` (rule R4). -/
theorem phaseA : ∀ D c e, ((0,0,c,D,e):Q) [fm]⊢* (0,0,c,0,e+D) := by
  intro D; induction' D with D ih <;> intro c e
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1)

/-- Opener: one `R5` then one `R1` seed the block loop. -/
theorem opener : ∀ c e, ((0,0,c+3,0,e):Q) [fm]⊢* (1,0,c,1,e) := by
  intro c e; step fm; step fm; finish

/-- One `R2,R1,R1` block: `-1` from `e`, `-2` from `c`, `+2` on `d`, `+1` on `a`. -/
theorem BLOCK : ∀ n a c d e,
    ((a+1,0,c+2*n,d,n+e):Q) [fm]⊢* (a+1+n,0,c,d+2*n,e) := by
  intro n; induction' n with k ih <;> intro a c d e
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · rw [show c+2*(k+1) = (c+2*k+1)+1 from by ring, show (k+1)+e = (k+e)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+2) e)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show (d+2)+2*k = d+2*(k+1) from by ring]
    finish

/-- `R3` drain: with `b = e = 0`, drain `a` into `c` (each `a` adds `4` to `c`). -/
theorem R3DRAIN : ∀ A c d, ((A,0,c,d,0):Q) [fm]⊢* (0,0,c+4*A,d,0) := by
  intro A; induction' A with A ih <;> intro c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (c+4) d)
    rw [show (c+4)+4*A = c+4*(A+1) from by ring]
    finish

/-- `R2` buildup: with `c = 0`, drain `e` (= `m`) into `b`. -/
theorem R2BUILD : ∀ m a b d, ((a+m,b,0,d,m):Q) [fm]⊢* (a,b+2*m,0,d,0) := by
  intro m; induction' m with k ih <;> intro a b d
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+2) d)
    rw [show (b+2)+2*k = b+2*(k+1) from by ring]
    finish

/-- General `b`/`a` drain (`e = 0`): drain `a` and `b` into `c` and `d`, using `R3` to
refill `c` and `R1` to consume `b`. Proven by bound induction on `5*A+5*B+c`. -/
theorem GDRAIN : ∀ N A B c d, 5*A+5*B+c ≤ N → (B = 0 ∨ 1 ≤ A + c) →
    ((A,B,c,d,0):Q) [fm]⊢* (0,0,c+4*A+3*B,d+B,0) := by
  intro N; induction' N with N ih
  · intro A B c d hN _
    obtain ⟨rfl, rfl, rfl⟩ : A = 0 ∧ B = 0 ∧ c = 0 := by omega
    simp only [Nat.mul_zero, Nat.add_zero]; finish
  · intro A B c d hN hH
    rcases B with _ | B''
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact R3DRAIN A c d
    · rcases c with _ | c''
      · have hA : 1 ≤ A := by rcases hH with h | h <;> omega
        obtain ⟨A'', rfl⟩ : ∃ A'', A = A'' + 1 := ⟨A-1, by omega⟩
        step fm
        apply stepStar_trans (ih A'' (B''+1) 4 d (by omega) (by omega))
        rw [show (4:ℕ)+4*A''+3*(B''+1) = 0+4*(A''+1)+3*(B''+1) from by ring]
        finish
      · step fm
        apply stepStar_trans (ih (A+1) B'' c'' (d+1) (by omega) (by omega))
        rw [show c''+4*(A+1)+3*B'' = (c''+1)+4*A+3*(B''+1) from by ring,
            show (d+1)+B'' = d+(B''+1) from by ring]
        finish

/-! ## Canonical → canonical macros -/

/-- Regime E (`e` runs out first, `c = 2d+3+g`): flush the leftover `a` with `R3`. -/
theorem macroE : ∀ d g, ((0,0,2*d+3+g,d,0):Q) [fm]⊢⁺ (0,0,4*d+4+g,2*d+1,0) := by
  intro d g
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,2*d+3+g,d,0):Q) [fm]⊢* (0,0,2*d+3+g,0,d) := by
    have h := phaseA d (2*d+3+g) 0
    rwa [show (0:ℕ)+d = d from by ring] at h
  have h2 : ((0,0,2*d+3+g,0,d):Q) [fm]⊢* (1,0,2*d+g,1,d) := by
    have h := opener (2*d+g) d
    rwa [show (2*d+g)+3 = 2*d+3+g from by ring] at h
  have h3 : ((1,0,2*d+g,1,d):Q) [fm]⊢* (1+d,0,g,2*d+1,0) := by
    have h := BLOCK d 0 g 1 0
    simp only [Nat.zero_add, Nat.add_zero] at h
    rw [show g+2*d = 2*d+g from by ring, show 1+2*d = 2*d+1 from by ring] at h
    exact h
  have h4 : ((1+d,0,g,2*d+1,0):Q) [fm]⊢* (0,0,4*d+4+g,2*d+1,0) := by
    have h := R3DRAIN (1+d) g (2*d+1)
    rw [show g+4*(1+d) = 4*d+4+g from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))

/-- Regime C, `c` odd (`c = 2m+3`, `d = m+f`, `1 ≤ f ≤ m`): `c` runs out, then bank the
leftover `e` into `b` and flush `a,b` into `c,d`. -/
theorem macroCodd : ∀ m f, 1 ≤ f → f ≤ m →
    ((0,0,2*m+3,m+f,0):Q) [fm]⊢⁺ (0,0,2*m+2*(m+f)+4,2*(m+f)+1,0) := by
  intro m f hf1 hf2
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 + f = 1 + m := ⟨1+m-f, by omega⟩
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*m+3,m+f,0):Q) [fm]⊢* (0,0,2*m+3,0,m+f) := by
    have h := phaseA (m+f) (2*m+3) 0
    rwa [show (0:ℕ)+(m+f) = m+f from by ring] at h
  have hop : ((0,0,2*m+3,0,m+f):Q) [fm]⊢* (1,0,2*m,1,m+f) := opener (2*m) (m+f)
  have hbl : ((1,0,2*m,1,m+f):Q) [fm]⊢* (1+m,0,0,1+2*m,f) := by
    have h := BLOCK m 0 0 1 f
    simp only [Nat.zero_add] at h
    exact h
  have hbu : ((1+m,0,0,1+2*m,f):Q) [fm]⊢* (a0,2*f,0,1+2*m,0) := by
    have h := R2BUILD f a0 0 (1+2*m)
    rw [ha0] at h
    simpa using h
  have hgd : ((a0,2*f,0,1+2*m,0):Q) [fm]⊢* (0,0,2*m+2*(m+f)+4,2*(m+f)+1,0) := by
    have h := GDRAIN (5*a0+5*(2*f)+0) a0 (2*f) 0 (1+2*m) (by omega) (Or.inr (by omega))
    rw [show (0:ℕ)+4*a0+3*(2*f) = 2*m+2*(m+f)+4 from by omega,
        show (1+2*m)+2*f = 2*(m+f)+1 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hbu hgd)))

/-- Regime C, `c` even (`c = 2m+4`, `d = m+f`, `1 ≤ f ≤ m+1`): as `macroCodd`, but a
single extra `R1` first consumes the residual `c = 1`. -/
theorem macroCeven : ∀ m f, 1 ≤ f → f ≤ m+1 →
    ((0,0,2*m+4,m+f,0):Q) [fm]⊢⁺ (0,0,2*m+2*(m+f)+5,2*(m+f)+1,0) := by
  intro m f hf1 hf2
  obtain ⟨f', rfl⟩ : ∃ f', f = f'+1 := ⟨f-1, by omega⟩
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 + f' = m+1 := ⟨m+1-f', by omega⟩
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*m+4,m+(f'+1),0):Q) [fm]⊢* (0,0,2*m+4,0,m+(f'+1)) := by
    have h := phaseA (m+(f'+1)) (2*m+4) 0
    rwa [show (0:ℕ)+(m+(f'+1)) = m+(f'+1) from by ring] at h
  have hop : ((0,0,2*m+4,0,m+(f'+1)):Q) [fm]⊢* (1,0,2*m+1,1,m+(f'+1)) := by
    have h := opener (2*m+1) (m+(f'+1))
    rwa [show (2*m+1)+3 = 2*m+4 from by ring] at h
  have hbl : ((1,0,2*m+1,1,m+(f'+1)):Q) [fm]⊢* (m+1,0,1,2*m+1,f'+1) := by
    have h := BLOCK m 0 1 1 (f'+1)
    simp only [Nat.zero_add] at h
    rw [show 1+2*m = 2*m+1 from by ring, show 1+m = m+1 from by ring] at h
    exact h
  have hR2 : ((m+1,0,1,2*m+1,f'+1):Q) [fm]⊢* (m,2,1,2*m+1,f') := by
    step fm; finish
  have hR1 : ((m,2,1,2*m+1,f'):Q) [fm]⊢* (m+1,1,0,2*m+2,f') := by
    step fm; rw [show 2*m+1+1 = 2*m+2 from by ring]; finish
  have hbu : ((m+1,1,0,2*m+2,f'):Q) [fm]⊢* (a0,1+2*f',0,2*m+2,0) := by
    have h := R2BUILD f' a0 1 (2*m+2)
    rw [ha0] at h
    exact h
  have hgd : ((a0,1+2*f',0,2*m+2,0):Q) [fm]⊢*
      (0,0,2*m+2*(m+(f'+1))+5,2*(m+(f'+1))+1,0) := by
    have h := GDRAIN (5*a0+5*(1+2*f')+0) a0 (1+2*f') 0 (2*m+2) (by omega) (Or.inr (by omega))
    rw [show (0:ℕ)+4*a0+3*(1+2*f') = 2*m+2*(m+(f'+1))+5 from by omega,
        show (2*m+2)+(1+2*f') = 2*(m+(f'+1))+1 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hR2 (stepStar_trans hR1 (stepStar_trans hbu hgd)))))

/-- The unified canonical → canonical macro on `1 ≤ d`, `d + 3 ≤ c`. -/
theorem macroStep : ∀ C D, 1 ≤ D → D + 3 ≤ C →
    ((0,0,C,D,0):Q) [fm]⊢⁺ (0,0,C+2*D+1,2*D+1,0) := by
  intro C D hD hDC
  rcases Nat.lt_or_ge C (2*D+3) with hlt | hge
  · -- regime C: C ≤ 2D+2
    rcases Nat.even_or_odd C with ⟨n, hn⟩ | ⟨n, hn⟩
    · -- C even: C = n + n, with n ≥ 2
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨f, hf⟩ : ∃ f, D = m + f := ⟨D - m, by omega⟩
      rw [hn, hf, show (m+2)+(m+2) = 2*m+4 from by ring]
      rw [show (2*m+4)+2*(m+f)+1 = 2*m+2*(m+f)+5 from by ring]
      exact macroCeven m f (by omega) (by omega)
    · -- C odd: C = 2n+1, with n ≥ 2
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨f, hf⟩ : ∃ f, D = m + f := ⟨D - m, by omega⟩
      rw [hn, hf, show 2*(m+1)+1 = 2*m+3 from by ring]
      rw [show (2*m+3)+2*(m+f)+1 = 2*m+2*(m+f)+4 from by ring]
      exact macroCodd m f (by omega) (by omega)
  · -- regime E: C ≥ 2D+3
    obtain ⟨g, rfl⟩ : ∃ g, C = 2*D+3+g := ⟨C-(2*D+3), by omega⟩
    rw [show (2*D+3+g)+2*D+1 = 4*D+4+g from by ring]
    exact macroE D g

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,8,3,0)) (by execute fm 12)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C D, q = ((0,0,C,D,0):Q) ∧ 1 ≤ D ∧ D + 3 ≤ C)
  · intro q hq
    obtain ⟨C, D, hq, hD, hDC⟩ := hq
    subst hq
    exact ⟨(0,0,C+2*D+1,2*D+1,0),
      ⟨C+2*D+1, 2*D+1, rfl, by omega, by omega⟩, macroStep C D hD hDC⟩
  · exact ⟨8, 3, rfl, by omega, by omega⟩

end Sz23_694_unofficial_186
