import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #175: [14/15, 9/22, 125/2, 11/7, 28/5]

Vector representation:
```
 1 -1 -1  1  0
-1  2  0  0 -1
-1  0  3  0  0
 0  0  0 -1  1
 2  0 -1  1  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,c,d,0)` with `d ≤ c`, and each such state reaches the next canonical
state via a clean macro `(c,d) ↦ (c+d+5, 2d+1)`. The `d` register doubles
(`d ↦ 2d+1`), so the orbit grows without bound. Each round drains `d` into `e`
(rule R4), opens with `R5`, then runs interleaved `R2,R1,R1` blocks (each moving
`-2` from `c`, `+2` to `d`, `-1` from `e`, `+1` to `a`) until either `e` runs out
(regime E, `c ≥ 2d+1`) or `c` runs out (regime C, `c ≤ 2d`). In regime E the
leftover `a` is flushed into `c` by `R3`; in regime C the leftover `e` is first
banked into `b` by `R2`, then `a` and `b` are drained into `c` and `d` by a
combined `R3`/`R1` flush. Both regimes land on `(0,0,c+d+5,2d+1,0)`. The gap
`c - d` grows by `4` each round (starting at `11`), so `d ≤ c` is preserved and
the family is closed. Only the first canonical state `(3,0)` needs a 1-step
bootstrap. (The bound `d ≤ c` matters: for `d > c` the fuel register runs out
early and the machine actually halts, so this family is exactly the non-halting
region reached from the start.)

Author: Claude Code (Opus 4.8)
Tokens used: 126055
-/

namespace Sz23_694_unofficial_175

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Phase A: drain register `d` into register `e` (rule R4). -/
theorem phaseA : ∀ D c e, ((0,0,c,D,e):Q) [fm]⊢* (0,0,c,0,e+D) := by
  intro D; induction' D with D ih <;> intro c e
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1)

/-- Opener: one `R5` step seeds the first block. -/
theorem opener : ∀ c e, ((0,0,c+1,0,e):Q) [fm]⊢* (2,0,c,1,e) := by
  intro c e; step fm; finish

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

/-- `R3` drain: with `b = e = 0`, drain `a` into `c` (each `a` adds `3` to `c`). -/
theorem R3DRAIN : ∀ A c d, ((A,0,c,d,0):Q) [fm]⊢* (0,0,c+3*A,d,0) := by
  intro A; induction' A with A ih <;> intro c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (c+3) d)
    rw [show (c+3)+3*A = c+3*(A+1) from by ring]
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
    ((A,B,c,d,0):Q) [fm]⊢* (0,0,c+3*A+2*B,d+B,0) := by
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
        apply stepStar_trans (ih A'' (B''+1) 3 d (by omega) (by omega))
        rw [show (3:ℕ)+3*A''+2*(B''+1) = 0+3*(A''+1)+2*(B''+1) from by ring]
        finish
      · step fm
        apply stepStar_trans (ih (A+1) B'' c'' (d+1) (by omega) (by omega))
        rw [show c''+3*(A+1)+2*B'' = (c''+1)+3*A+2*(B''+1) from by ring,
            show (d+1)+B'' = d+(B''+1) from by ring]
        finish

/-! ## Canonical → canonical macros -/

/-- Regime E (`e` runs out first, `c = 2d+1+g`): flush the leftover `a` with `R3`. -/
theorem macroE : ∀ d g, ((0,0,2*d+1+g,d,0):Q) [fm]⊢⁺ (0,0,3*d+g+6,2*d+1,0) := by
  intro d g
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*d+1+g,d,0):Q) [fm]⊢* (0,0,2*d+1+g,0,d) := by
    have h := phaseA d (2*d+1+g) 0
    rwa [show (0:ℕ)+d = d from by ring] at h
  have hop : ((0,0,2*d+1+g,0,d):Q) [fm]⊢* (2,0,2*d+g,1,d) := by
    have h := opener (2*d+g) d
    rwa [show (2*d+g)+1 = 2*d+1+g from by ring] at h
  have hbl : ((2,0,2*d+g,1,d):Q) [fm]⊢* (2+d,0,g,2*d+1,0) := by
    have h := BLOCK d 1 g 1 0
    rw [show g+2*d = 2*d+g from by ring, show d+0 = d from by ring,
        show 1+1+d = 2+d from by ring, show 1+2*d = 2*d+1 from by ring] at h
    exact h
  have htl : ((2+d,0,g,2*d+1,0):Q) [fm]⊢* (0,0,3*d+g+6,2*d+1,0) := by
    have h := R3DRAIN (2+d) g (2*d+1)
    rwa [show g+3*(2+d) = 3*d+g+6 from by ring] at h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl htl))

/-- Regime C, `c` odd (`c = 2n+1`, `d = n+f`, `1 ≤ f ≤ n+1`): `c` runs out, then
bank the leftover `e` into `b` and flush `a,b` into `c,d`. -/
theorem macroC0 : ∀ n f, 1 ≤ f → f ≤ n+1 →
    ((0,0,2*n+1,n+f,0):Q) [fm]⊢⁺ (0,0,3*n+f+6,2*n+2*f+1,0) := by
  intro n f h1 h2
  obtain ⟨f', rfl⟩ : ∃ f', f = f'+1 := ⟨f-1, by omega⟩
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 + f' = n+1 := ⟨n+1-f', by omega⟩
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*n+1,n+(f'+1),0):Q) [fm]⊢* (0,0,2*n+1,0,n+(f'+1)) := by
    have h := phaseA (n+(f'+1)) (2*n+1) 0
    rwa [show (0:ℕ)+(n+(f'+1)) = n+(f'+1) from by ring] at h
  have hop : ((0,0,2*n+1,0,n+(f'+1)):Q) [fm]⊢* (2,0,2*n,1,n+(f'+1)) :=
    opener (2*n) (n+(f'+1))
  have hbl : ((2,0,2*n,1,n+(f'+1)):Q) [fm]⊢* (2+n,0,0,2*n+1,f'+1) := by
    have h := BLOCK n 1 0 1 (f'+1)
    rw [show (0:ℕ)+2*n = 2*n from by ring, show n+(f'+1) = n+(f'+1) from by ring,
        show 1+1+n = 2+n from by ring, show 1+2*n = 2*n+1 from by ring] at h
    exact h
  have hbu : ((2+n,0,0,2*n+1,f'+1):Q) [fm]⊢* (A0,2*(f'+1),0,2*n+1,0) := by
    have h := R2BUILD (f'+1) A0 0 (2*n+1)
    rw [show A0+(f'+1) = 2+n from by omega, show (0:ℕ)+2*(f'+1) = 2*(f'+1) from by ring] at h
    exact h
  have htl : ((A0,2*(f'+1),0,2*n+1,0):Q) [fm]⊢* (0,0,3*n+(f'+1)+6,2*n+2*(f'+1)+1,0) := by
    have h := GDRAIN (5*A0+5*(2*(f'+1))+0) A0 (2*(f'+1)) 0 (2*n+1) (by omega) (by omega)
    rw [show (0:ℕ)+3*A0+2*(2*(f'+1)) = 3*n+(f'+1)+6 from by omega,
        show (2*n+1)+2*(f'+1) = 2*n+2*(f'+1)+1 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl (stepStar_trans hbu htl)))

/-- Regime C, `c` even (`c = 2n+2`, `d = n+f`, `1 ≤ f ≤ n+2`): as `macroC0`, but a
final `R2,R1` first consumes the leftover `c = 1`. -/
theorem macroC1 : ∀ n f, 1 ≤ f → f ≤ n+2 →
    ((0,0,2*n+2,n+f,0):Q) [fm]⊢⁺ (0,0,3*n+f+7,2*n+2*f+1,0) := by
  intro n f h1 h2
  obtain ⟨f', rfl⟩ : ∃ f', f = f'+1 := ⟨f-1, by omega⟩
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 + f' = n+2 := ⟨n+2-f', by omega⟩
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*n+2,n+(f'+1),0):Q) [fm]⊢* (0,0,2*n+2,0,n+(f'+1)) := by
    have h := phaseA (n+(f'+1)) (2*n+2) 0
    rwa [show (0:ℕ)+(n+(f'+1)) = n+(f'+1) from by ring] at h
  have hop : ((0,0,2*n+2,0,n+(f'+1)):Q) [fm]⊢* (2,0,2*n+1,1,n+(f'+1)) := by
    have h := opener (2*n+1) (n+(f'+1))
    rwa [show (2*n+1)+1 = 2*n+2 from by ring] at h
  have hbl : ((2,0,2*n+1,1,n+(f'+1)):Q) [fm]⊢* (n+2,0,1,2*n+1,f'+1) := by
    have h := BLOCK n 1 1 1 (f'+1)
    rw [show 1+2*n = 2*n+1 from by ring, show n+(f'+1) = n+(f'+1) from by ring,
        show 1+1+n = n+2 from by ring] at h
    exact h
  have hcl : ((n+2,0,1,2*n+1,f'+1):Q) [fm]⊢* (n+2,1,0,2*n+2,f') := by
    step fm; step fm; finish
  have hbu : ((n+2,1,0,2*n+2,f'):Q) [fm]⊢* (A0,1+2*f',0,2*n+2,0) := by
    have h := R2BUILD f' A0 1 (2*n+2)
    rw [show A0+f' = n+2 from hA0] at h
    exact h
  have htl : ((A0,1+2*f',0,2*n+2,0):Q) [fm]⊢* (0,0,3*n+(f'+1)+7,2*n+2*(f'+1)+1,0) := by
    have h := GDRAIN (5*A0+5*(1+2*f')+0) A0 (1+2*f') 0 (2*n+2) (by omega) (by omega)
    rw [show (0:ℕ)+3*A0+2*(1+2*f') = 3*n+(f'+1)+7 from by omega,
        show (2*n+2)+(1+2*f') = 2*n+2*(f'+1)+1 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hcl (stepStar_trans hbu htl))))

/-- The unified canonical → canonical macro on `1 ≤ c`, `d ≤ c`. -/
theorem macroStep : ∀ c d, 1 ≤ c → d ≤ c →
    ((0,0,c,d,0):Q) [fm]⊢⁺ (0,0,c+d+5,2*d+1,0) := by
  intro c d hc hdc
  rcases Nat.lt_or_ge c (2*d+1) with hlt | hge
  · -- regime C: d ≤ c ≤ 2d
    rcases Nat.even_or_odd c with ⟨n, hn⟩ | ⟨n, hn⟩
    · -- c even: c = n + n, with c ≥ 2 so n ≥ 1; write c = 2m+2
      obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      obtain ⟨f, hf⟩ : ∃ f, d = m+f := ⟨d-m, by omega⟩
      subst hn hf
      have h := macroC1 m f (by omega) (by omega)
      rw [show (m+1)+(m+1)+(m+f)+5 = 3*m+f+7 from by ring,
          show 2*(m+f)+1 = 2*m+2*f+1 from by ring,
          show (m+1)+(m+1) = 2*m+2 from by ring]
      exact h
    · -- c odd: c = 2n+1
      obtain ⟨f, hf⟩ : ∃ f, d = n+f := ⟨d-n, by omega⟩
      subst hn hf
      have h := macroC0 n f (by omega) (by omega)
      rw [show (2*n+1)+(n+f)+5 = 3*n+f+6 from by ring,
          show 2*(n+f)+1 = 2*n+2*f+1 from by ring]
      exact h
  · -- regime E: c ≥ 2d+1
    obtain ⟨g, rfl⟩ : ∃ g, c = 2*d+1+g := ⟨c-(2*d+1), by omega⟩
    have h := macroE d g
    rw [show (2*d+1+g)+d+5 = 3*d+g+6 from by ring]
    exact h

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,3,0,0)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ c d, q = ((0,0,c,d,0):Q) ∧ 1 ≤ c ∧ d ≤ c)
  · intro q hq
    obtain ⟨c, d, hq, hc, hdc⟩ := hq
    subst hq
    exact ⟨(0,0,c+d+5,2*d+1,0), ⟨c+d+5, 2*d+1, rfl, by omega, by omega⟩, macroStep c d hc hdc⟩
  · exact ⟨3, 0, rfl, by omega, by omega⟩

end Sz23_694_unofficial_175
