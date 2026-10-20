import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_156

/-!
# sz23_694_unofficial #158: [14/15, 1/18, 63/2, 11/3, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -2  0  0  0
-1  2  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It is proven equivalent to #156: `halts_iff_156 : halts fm c₀ ↔ halts fm156 c156₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #156 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #156.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #156` section further down assembles them into a shared
driver.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_158

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, e⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Kick-off (`R1,R3`): from `(0,1,C+1,0,f)` reach `(0,2,C,2,f)`. -/
theorem opening : ∀ C f, (⟨0, 1, C+1, 0, f⟩ : Q) [fm]⊢* ⟨0, 2, C, 2, f⟩ := by
  intro C f; step fm; step fm; finish

/-- Super-round (`R1,R1,R3` repeated): with `b = 2`, every two units of `c` add one
to `a` and three to `d`. -/
theorem superC : ∀ n j c d f,
    (⟨j, 2, c + 2*n, d, f⟩ : Q) [fm]⊢* ⟨j+n, 2, c, d + 3*n, f⟩ := by
  intro n; induction n with
  | zero =>
    intro j c d f
    rw [show c + 2*0 = c from by ring, show j+0 = j from by ring, show d + 3*0 = d from by ring]
    finish
  | succ n ih =>
    intro j c d f
    rw [show c + 2*(n+1) = (c + 2*n) + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (j+1) c (d+3) f)
    rw [show j+1+n = j+(n+1) from by ring, show (d+3) + 3*n = d + 3*(n+1) from by ring]
    finish

/-- Carry drain (`R3,R2` repeated), `b` oscillating `1 ↔ 3`: every two units of `a`
add one to `d`. -/
theorem adrain13 : ∀ n a d f,
    (⟨a + 2*n, 1, 0, d, f⟩ : Q) [fm]⊢* ⟨a, 1, 0, d+n, f⟩ := by
  intro n; induction n with
  | zero => intro a d f; rw [show a + 2*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ n ih =>
    intro a d f
    rw [show a + 2*(n+1) = (a + 2*n) + 2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+n = d+(n+1) from by ring]; finish

/-- Carry drain (`R2,R3` repeated), `b` oscillating `2 ↔ 0`: every two units of `a`
add one to `d`. -/
theorem adrain20 : ∀ n a d f,
    (⟨a + 2*n, 2, 0, d, f⟩ : Q) [fm]⊢* ⟨a, 2, 0, d+n, f⟩ := by
  intro n; induction n with
  | zero => intro a d f; rw [show a + 2*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ n ih =>
    intro a d f
    rw [show a + 2*(n+1) = (a + 2*n) + 2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+n = d+(n+1) from by ring]; finish

/-- Register-transfer drain (`R4` repeated): with `a = c = 0`, every unit of `b` is
moved into `e`. -/
theorem drain4 : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+b⟩ := by
  intro b; induction b with
  | zero => intro d e; rw [show e+0 = e from by ring]; finish
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+1))
    rw [show (e+1)+b = e+(b+1) from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 4)` (`D = 4k+4`): `(0,0,0,4k+4,g+1) ⊢⁺ (0,0,0,7k+7,g+1)`. -/
theorem macro0 : ∀ k g, (⟨0, 0, 0, 4*k+4, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+7, g+1⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (drain5 (4*k+4) 0 (g+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (opening (4*k+3) g)
  rw [show 4*k+3 = 1 + 2*(2*k+1) from by ring]
  apply stepStar_trans (superC (2*k+1) 0 1 2 g)
  rw [show 0 + (2*k+1) = 2*k+1 from by ring, show 2 + 3*(2*k+1) = 6*k+5 from by ring]
  step fm
  rw [show 2*k+1+1 = 0 + 2*(k+1) from by ring]
  apply stepStar_trans (adrain13 (k+1) 0 (6*k+6) g)
  rw [show (6*k+6) + (k+1) = 7*k+7 from by ring]
  apply stepStar_trans (drain4 1 (7*k+7) g)
  finish

/-- Macro-step for `D ≡ 1 (mod 4)` (`D = 4k+1`): `(0,0,0,4k+1,g+1) ⊢⁺ (0,0,0,7k+2,g+2)`. -/
theorem macro1 : ∀ k g, (⟨0, 0, 0, 4*k+1, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+2, g+2⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (drain5 (4*k+1) 0 (g+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (opening (4*k) g)
  rw [show 4*k = 0 + 2*(2*k) from by ring]
  apply stepStar_trans (superC (2*k) 0 0 2 g)
  rw [show 2 + 3*(2*k) = 6*k+2 from by ring]
  apply stepStar_trans (adrain20 k 0 (6*k+2) g)
  rw [show (6*k+2) + k = 7*k+2 from by ring]
  apply stepStar_trans (drain4 2 (7*k+2) g)
  finish

/-- Macro-step for `D ≡ 2 (mod 4)` (`D = 4k+2`): `(0,0,0,4k+2,g+1) ⊢⁺ (0,0,0,7k+4,g+3)`. -/
theorem macro2 : ∀ k g, (⟨0, 0, 0, 4*k+2, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+4, g+3⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (drain5 (4*k+2) 0 (g+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (opening (4*k+1) g)
  rw [show 4*k+1 = 1 + 2*(2*k) from by ring]
  apply stepStar_trans (superC (2*k) 0 1 2 g)
  rw [show 0 + 2*k = 2*k from by ring, show 2 + 3*(2*k) = 6*k+2 from by ring]
  step fm
  rw [show 2*k + 1 = 1 + 2*k from by ring]
  apply stepStar_trans (adrain13 k 1 (6*k+3) g)
  rw [show (6*k+3) + k = 7*k+3 from by ring]
  step fm
  apply stepStar_trans (drain4 3 (7*k+4) g)
  finish

/-- Macro-step for `D ≡ 3 (mod 4)` (`D = 4k+3`): `(0,0,0,4k+3,g+1) ⊢⁺ (0,0,0,7k+5,g)`. -/
theorem macro3 : ∀ k g, (⟨0, 0, 0, 4*k+3, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+5, g⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (drain5 (4*k+3) 0 (g+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (opening (4*k+2) g)
  rw [show 4*k+2 = 0 + 2*(2*k+1) from by ring]
  apply stepStar_trans (superC (2*k+1) 0 0 2 g)
  rw [show 0 + (2*k+1) = 1 + 2*k from by ring, show 2 + 3*(2*k+1) = 6*k+5 from by ring]
  apply stepStar_trans (adrain20 k 1 (6*k+5) g)
  rw [show (6*k+5) + k = 7*k+5 from by ring]
  step fm; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

/-!
## Equivalence with #156

#158 and #156 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state, so a
shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).  A canonical state with
counter `0` simply drains the size register and dies, on both sides.
-/

/-- Machine #156. -/
abbrev fm156 := Sz23_694_unofficial_156.fm

/-- The start configuration of #156. -/
abbrev c156₀ := Sz23_694_unofficial_156.c₀

/-- The shared abstract driver: `(V, C)` stands for the size `V + 1` together with the
counter `C`, which is the register that can die. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 4 = 0 then (7*(p.1/4)+1, p.2 + 1)
  else if p.1 % 4 = 1 then (7*(p.1/4)+3, p.2 + 2)
  else if p.1 % 4 = 2 then (7*(p.1/4)+4, p.2 - 1)
  else (7*(p.1/4)+6, p.2)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #158. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 0, p.1 + 1, p.2⟩

/-- The driver state as a canonical state of #156. -/
def emb156 : ℕ × ℕ → Sz23_694_unofficial_156.Q := fun p ↦ ⟨0, 0, 0, p.1 + 1, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (4*q, C+1) = (7*q+1, C+2) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (4*q+1, C+1) = (7*q+3, C+3) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (4*q+2, C+1) = (7*q+4, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep3 (q C : ℕ) : dstep (4*q+3, C+1) = (7*q+6, C+1) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 ⟩ : ∃ q, V = 4*q ∨ V = 4*q+1 ∨ V = 4*q+2 ∨ V = 4*q+3 := ⟨V/4, by omega⟩
  · subst h0
    have h := macro1 q C
    rw [show 7*q+2 = 7*q+1+1 from by ring] at h
    rw [dstep0]
    simpa only [emb] using h
  · subst h1
    have h := macro2 q C
    rw [show 4*q+2 = 4*q+1+1 from by ring, show 7*q+4 = 7*q+3+1 from by ring] at h
    rw [dstep1]
    simpa only [emb] using h
  · subst h2
    have h := macro3 q C
    rw [show 4*q+3 = 4*q+2+1 from by ring, show 7*q+5 = 7*q+4+1 from by ring] at h
    rw [dstep2]
    simpa only [emb] using h
  · subst h3
    have h := macro0 q C
    rw [show 4*q+4 = 4*q+3+1 from by ring, show 7*q+7 = 7*q+6+1 from by ring] at h
    rw [dstep3]
    simpa only [emb] using h

theorem drive156 : ∀ p, ¬ Dead p → (emb156 p) [fm156]⊢⁺ (emb156 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 ⟩ : ∃ q, V = 4*q ∨ V = 4*q+1 ∨ V = 4*q+2 ∨ V = 4*q+3 := ⟨V/4, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_156.macro1 q C
    rw [show 7*q+2 = 7*q+1+1 from by ring] at h
    rw [dstep0]
    simpa only [emb156] using h
  · subst h1
    have h := Sz23_694_unofficial_156.macro2 q C
    rw [show 4*q+2 = 4*q+1+1 from by ring, show 7*q+4 = 7*q+3+1 from by ring] at h
    rw [dstep1]
    simpa only [emb156] using h
  · subst h2
    have h := Sz23_694_unofficial_156.macro3 q C
    rw [show 4*q+3 = 4*q+2+1 from by ring, show 7*q+5 = 7*q+4+1 from by ring] at h
    rw [dstep2]
    simpa only [emb156] using h
  · subst h3
    have h := Sz23_694_unofficial_156.macro0 q C
    rw [show 4*q+4 = 4*q+3+1 from by ring, show 7*q+7 = 7*q+6+1 from by ring] at h
    rw [dstep3]
    simpa only [emb156] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  have h := drain5 (V + 1) 0 0
  rw [show (0:ℕ)+(V + 1) = (V + 1) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

theorem dead_halts156 : ∀ p, Dead p → halts fm156 (emb156 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb156]
  have h := Sz23_694_unofficial_156.drain5 (V + 1) 0 0
  rw [show (0:ℕ)+(V + 1) = (V + 1) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

/-- **#158 halts iff #156 halts.** -/
theorem halts_iff_156 : halts fm c₀ ↔ halts fm156 c156₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive156 dead_halts dead_halts156 (0, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_156.bootstrap).symm)

end Sz23_694_unofficial_158
