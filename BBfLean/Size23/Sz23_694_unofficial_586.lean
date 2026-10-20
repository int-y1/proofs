import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_30

/-!
# sz23_694_unofficial #586: [81/35, 1/33, 25/3, 22/25, 21/2]

Vector representation:
```
 0  4 -1 -1  0
 0 -1  0  0 -1
 0 -1  2  0  0
 1  0 -2  0  1
-1  1  0  1  0
```

This Fractran program may be a Cryptid.

It is proven equivalent to #30: `halts_iff_30 : halts fm c₀ ↔ halts fm30 c30₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #30 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #30.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #30` section further down assembles them into a shared
driver.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_586

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+4, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+2, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- Register-transfer drain (`R4` repeated): with `b = d = 0`, every two units of
`c` are peeled, adding one to `a` and one to `e`. -/
theorem r4drain : ∀ k a r e, (⟨a, 0, r+2*k, 0, e⟩ : Q) [fm]⊢* ⟨a+k, 0, r, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a r e; rw [show r+2*0 = r from by ring, show a+0 = a from by ring,
      show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a r e
    rw [show r+2*(k+1) = (r+2*k)+2 from by ring]
    step fm
    apply stepStar_trans (ih (a+1) r (e+1))
    rw [show (a+1)+k = a+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]; finish

/-- Drain (`R2` repeated): with `c = d = 0`, every unit of `b` cancels one unit of
`e`. -/
theorem r2drain : ∀ p x e, (⟨x, p, 0, 0, e+p⟩ : Q) [fm]⊢* ⟨x, 0, 0, 0, e⟩ := by
  intro p; induction p with
  | zero => intro x e; rw [show e+0 = e from by ring]; finish
  | succ p ih =>
    intro x e
    rw [show e+(p+1) = (e+p)+1 from by ring]
    step fm
    exact ih x e

/-- Drain (`R5,R2` repeated): with `b = c = 0`, every unit of `e` is moved into `d`,
decrementing `a`. -/
theorem r5r2drain : ∀ n x d, (⟨x+n, 0, 0, d, n⟩ : Q) [fm]⊢* ⟨x, 0, 0, d+n, 0⟩ := by
  intro n; induction n with
  | zero => intro x d; rw [show x+0 = x from by ring, show d+0 = d from by ring]; finish
  | succ n ih =>
    intro x d
    rw [show x+(n+1) = (x+n)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih x (d+1))
    rw [show (d+1)+n = d+(n+1) from by ring]; finish

/-- Drain (`R3` repeated): with `d = 0`, every unit of `b` is moved into `c`, adding
two to `c`. -/
theorem rdrain : ∀ b x c, (⟨x, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨x, 0, c+2*b, 0, 0⟩ := by
  intro b; induction b with
  | zero => intro x c; rw [show c+2*0 = c from by ring]; finish
  | succ b ih =>
    intro x c
    step fm
    apply stepStar_trans (ih x (c+2))
    rw [show (c+2)+2*b = c+2*(b+1) from by ring]; finish

/-- Growth super-round (`R3,R1,R1` repeated): with `b ≥ 1` and `c = e = 0`, the
invariant `2b + c + 7d` is preserved, so the loop drains `b` and `d` and finishes
(via `rdrain`) at `c = 2(b+1)+7d`. -/
theorem growthloop : ∀ D x b, (⟨x, b+1, 0, D, 0⟩ : Q) [fm]⊢* ⟨x, 0, 2*(b+1)+7*D, 0, 0⟩ := by
  intro D
  induction' D using Nat.strongRecOn with D ih
  intro x b
  rcases D with _ | _ | D''
  · apply stepStar_trans (rdrain (b+1) x 0)
    rw [show 0+2*(b+1) = 2*(b+1)+7*0 from by ring]; finish
  · step fm; step fm
    apply stepStar_trans (rdrain (b+4) x 1)
    rw [show 1+2*(b+4) = 2*(b+1)+7*1 from by ring]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih D'' (by omega) x (b+7))
    rw [show 2*((b+7)+1)+7*D'' = 2*(b+1)+7*(D''+2) from by ring]; finish

/-- Macro-step for `c` even (`c = 2k+2`): `(a+1,0,2k+2,0,0) ⊢⁺ (a,0,7k+16,0,0)`. -/
theorem evenmacro : ∀ A k, (⟨A+1, 0, 2*(k+1), 0, 0⟩ : Q) [fm]⊢⁺ ⟨A, 0, 7*k+16, 0, 0⟩ := by
  intro A k
  rw [show (2*(k+1):ℕ) = 0+2*(k+1) from by ring]
  apply stepStar_stepPlus_stepPlus (r4drain (k+1) (A+1) 0 0)
  rw [show (0:ℕ)+(k+1) = k+1 from by ring]
  apply stepStar_stepPlus_stepPlus (r5r2drain (k+1) (A+1) 0)
  rw [show (0:ℕ)+(k+1) = k+1 from by ring]
  step fm
  apply stepStar_trans (growthloop (k+2) A 0)
  rw [show 2*(0+1)+7*(k+2) = 7*k+16 from by ring]; finish

/-- Macro-step for `c` odd (`c = 2m+13`): `(a,0,2m+13,0,0) ⊢⁺ (a+3,0,7m+16,0,0)`. -/
theorem oddmacro : ∀ a m, (⟨a, 0, 2*m+13, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a+3, 0, 7*m+16, 0, 0⟩ := by
  intro a m
  rw [show 2*m+13 = 1+2*(m+6) from by ring]
  apply stepStar_stepPlus_stepPlus (r4drain (m+6) a 1 0)
  rw [show (0:ℕ)+(m+6) = m+6 from by ring, show a+(m+6) = (a+m+5)+1 from by ring]
  step fm; step fm
  rw [show m+6 = (m+1)+5 from by ring]
  apply stepStar_trans (r2drain 5 (a+m+5) (m+1))
  rw [show a+m+5 = (a+4)+(m+1) from by ring]
  apply stepStar_trans (r5r2drain (m+1) (a+4) 0)
  rw [show (0:ℕ)+(m+1) = m+1 from by ring]
  step fm
  apply stepStar_trans (growthloop (m+2) (a+3) 0)
  rw [show 2*(0+1)+7*(m+2) = 7*m+16 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(3,0,2,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨3, 0, 2, 0, 0⟩ : Q) := by
  execute fm 18

/-!
## Equivalence with #30

#586 and #30 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(counter, size)` — #30 states the even rule as `2*m` where #586 states it
as `2*(k+1)`, and the two agree wherever both apply — so a shared driver compares them
(see `BBfLean/Size23/Conjugacy.lean`).

Here the counter is register `a` and the machine dies only on an *even* size, so `Dead`
carries the parity.  Every macro output is `≥ 16`, so the driver carries `V` with size
`V + 16`; that is what keeps both rules applicable (#586's odd rule needs size `≥ 13`,
and #30 has a one-off `macro9` for size `9` that the driver never needs).  Both machines
reach the driver state `(C, V) = (2, 0)`, i.e. carry `2` at size `16`.
-/

/-- Machine #30. -/
abbrev fm30 := Sz23_694_unofficial_30.fm

/-- The start configuration of #30. -/
abbrev c30₀ := Sz23_694_unofficial_30.c₀

/-- The shared abstract driver: `(C, V)` is the carry `C` together with the size `V + 16`. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.2 % 2 = 0 then (p.1 - 1, 7*(p.2/2) + 49) else (p.1 + 3, 7*(p.2/2) + 14)

/-- The driver is dead when the carry hits `0` on an even size. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 % 2 = 0 ∧ p.1 = 0

/-- The driver state as a canonical state of #586. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨p.1, 0, p.2 + 16, 0, 0⟩

/-- The driver state as a canonical state of #30. -/
def emb30 : ℕ × ℕ → Sz23_694_unofficial_30.Q := fun p ↦ ⟨p.1, 0, 0, p.2 + 16, 0⟩

theorem dstep_even (A j : ℕ) : dstep (A+1, 2*j) = (A, 7*j+49) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep_odd (C j : ℕ) : dstep (C, 2*j+1) = (C+3, 7*j+14) := by
  simp only [dstep]; rw [ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨C, V⟩ hD
  obtain ⟨j, hj | hj⟩ : ∃ j, V = 2*j ∨ V = 2*j+1 := ⟨V/2, by omega⟩
  · obtain ⟨A, rfl⟩ : ∃ A, C = A+1 := ⟨C-1, by simp only [Dead, hj] at hD; omega⟩
    subst hj
    have h := evenmacro A (j+7)
    rw [show 2*((j+7)+1) = 2*j+16 from by ring,
        show 7*(j+7)+16 = 7*j+49+16 from by ring] at h
    rw [dstep_even]
    simpa only [emb] using h
  · subst hj
    have h := oddmacro C (j+2)
    rw [show 2*(j+2)+13 = 2*j+1+16 from by ring,
        show 7*(j+2)+16 = 7*j+14+16 from by ring] at h
    rw [dstep_odd]
    simpa only [emb] using h

theorem drive30 : ∀ p, ¬ Dead p → (emb30 p) [fm30]⊢⁺ (emb30 (dstep p)) := by
  rintro ⟨C, V⟩ hD
  obtain ⟨j, hj | hj⟩ : ∃ j, V = 2*j ∨ V = 2*j+1 := ⟨V/2, by omega⟩
  · obtain ⟨A, rfl⟩ : ∃ A, C = A+1 := ⟨C-1, by simp only [Dead, hj] at hD; omega⟩
    subst hj
    have h := Sz23_694_unofficial_30.macro_even (j+8) A
    rw [show 2*(j+8) = 2*j+16 from by ring,
        show 7*(j+8)+9 = 7*j+49+16 from by ring] at h
    rw [dstep_even]
    simpa only [emb30] using h
  · subst hj
    have h := Sz23_694_unofficial_30.macro_odd (j+2) C
    rw [show 2*(j+2)+13 = 2*j+1+16 from by ring,
        show 7*(j+2)+16 = 7*j+14+16 from by ring] at h
    rw [dstep_odd]
    simpa only [emb30] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨C, V⟩ ⟨hV, hC⟩
  simp only at hV hC
  subst hC
  obtain ⟨j, rfl⟩ : ∃ j, V = 2*j := ⟨V/2, by omega⟩
  simp only [emb]
  have h₁ := r4drain (j+8) 0 0 0
  rw [show (0:ℕ)+2*(j+8) = 2*j+16 from by ring, show (0:ℕ)+(j+8) = j+8 from by ring] at h₁
  have h₂ := r5r2drain (j+8) 0 0
  rw [show (0:ℕ)+(j+8) = j+8 from by ring] at h₂
  exact stepStar_halts (stepStar_trans h₁ h₂) (halted_halts (by rfl))

theorem dead_halts30 : ∀ p, Dead p → halts fm30 (emb30 p) := by
  rintro ⟨C, V⟩ ⟨hV, hC⟩
  simp only at hV hC
  subst hC
  obtain ⟨j, rfl⟩ : ∃ j, V = 2*j := ⟨V/2, by omega⟩
  simp only [emb30]
  have h₁ := Sz23_694_unofficial_30.up (j+8) 0 0 0
  rw [show (0:ℕ)+2*(j+8) = 2*j+16 from by ring, show (0:ℕ)+(j+8) = j+8 from by ring] at h₁
  have h₂ := Sz23_694_unofficial_30.cdrain (j+8) 0 0 0
  rw [show (0:ℕ)+(j+8) = j+8 from by ring] at h₂
  exact stepStar_halts (stepStar_trans h₁ h₂) (halted_halts (by rfl))

/-- **#586 halts iff #30 halts.** -/
theorem halts_iff_30 : halts fm c₀ ↔ halts fm30 c30₀ := by
  have p586 : c₀ [fm]⊢* (emb (2, 0)) := by
    have h := evenmacro 2 0
    rw [show 2*(0+1) = 2 from by ring, show 7*0+16 = 0+16 from by ring] at h
    exact stepStar_trans bootstrap (stepPlus_stepStar h)
  have p30 : c30₀ [fm30]⊢* (emb30 (2, 0)) := by
    have h₁ := Sz23_694_unofficial_30.macro_even 0 0
    rw [show 2*0 = 0 from by ring, show 7*0+9 = 9 from by ring] at h₁
    have h₂ := Sz23_694_unofficial_30.macro9 0
    have h₃ := Sz23_694_unofficial_30.macro_even 1 2
    rw [show 2*1 = 2 from by ring, show 7*1+9 = 0+16 from by ring] at h₃
    exact stepPlus_stepStar (stepPlus_trans h₁ (stepPlus_trans h₂ h₃))
  exact (Conj.halts_iff_of_stepStar p586).trans
    ((Conj.halts_iff_of_driver drive drive30 dead_halts dead_halts30 (2, 0)).trans
      (Conj.halts_iff_of_stepStar p30).symm)

end Sz23_694_unofficial_586
