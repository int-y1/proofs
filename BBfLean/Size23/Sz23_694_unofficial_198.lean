import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #198: [16/15, 33/14, 55/2, 49/11, 3/7]

Vector representation:
```
 4 -1 -1  0  0
-1  1  0 -1  1
-1  0  1  0  1
 0  0  0  2 -1
 0  1  0 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

Starting from `c₀`, the orbit settles into the canonical family `(0, 0, C, 0, E)`
(only the registers `c` and `e` are nonzero). One macro-step maps
`(0, 0, C, 0, E) ⊢⁺ (0, 0, C + 4E + 1, 0, 8E)`, a clean affine "odometer": `E`
octuples every round while `C` picks up `4E + 1`. The macro decomposes into six
reusable phases: `phaseA` doubles `e` into `d` via `R4` (`E`→`2E`); a single `R5`
then `R1` prime the interleaved loop; `phaseC` is the `R2,R1` super-round that drains
`c` while shifting `d` into `(a, e)`; `phaseD` is the `R2` drain of `d` into `b`;
`phaseE` is the `R3,R1` super-round draining `b` back into `a` and `e`; and `phaseF`
is the final `R3` drain of `a` into `c` and `e`, refilling the canonical `(c, e)`.

## The proof

The invariant `P` is a canonical state `(0, 0, C, 0, E)` with `1 ≤ C`, `1 ≤ E`,
`C ≤ 2E` and `E ≤ 2C`. These bounds are exactly what the macro's phases require
(they keep every `R2`/`R3` drain long enough) and they are preserved by the map
`(C, E) ↦ (C + 4E + 1, 8E)`, so `progress_nonhalt` closes the goal. The orbit grows
without bound (`E = 8^k`), so the machine never halts.

Author: Claude Opus 4.8
Tokens used: 114507
-/

namespace Sz23_694_unofficial_198

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase A (`R4` repeated): with `a = b = 0`, drain `e` into `d`, doubling. -/
theorem phaseA : ∀ n C d, (⟨0, 0, C, d, n⟩ : Q) [fm]⊢* ⟨0, 0, C, d+2*n, 0⟩ := by
  intro n; induction n with
  | zero => intro C d; rw [show d+2*0 = d from by ring]; finish
  | succ n ih =>
    intro C d
    step fm
    apply stepStar_trans (ih C (d+2))
    rw [show (d+2)+2*n = d+2*(n+1) from by ring]; finish

/-- Phase C (`R2,R1` super-round repeated): with `a ≥ 1`, drain `c`, moving `d` into
`(a, e)` — each round `a += 3`, `c -= 1`, `d -= 1`, `e += 1`. -/
theorem phaseC : ∀ n a d e, (⟨a+1, 0, n, d+n, e⟩ : Q) [fm]⊢* ⟨a+1+3*n, 0, 0, d, e+n⟩ := by
  intro n; induction n with
  | zero =>
    intro a d e
    rw [show d+0 = d from by ring, show a+1+3*0 = a+1 from by ring, show e+0 = e from by ring]
    finish
  | succ n ih =>
    intro a d e
    rw [show d+(n+1) = (d+n)+1 from by ring]
    step fm
    step fm
    apply stepStar_trans (ih (a+3) d (e+1))
    rw [show a+3+1+3*n = a+1+3*(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]
    finish

/-- A single `R2` step, generic over the (symbolic) accumulator `b`. -/
theorem stepD1 : ∀ a b n e, (⟨a+1, b, 0, n+1, e⟩ : Q) [fm]⊢ ⟨a, b+1, 0, n, e+1⟩ := by
  intro a b n e
  rcases b with _ | b <;> rfl

/-- Phase D (`R2` repeated): with `c = 0`, drain `d` into `b`. -/
theorem phaseD : ∀ n a b e, (⟨a+n, b, 0, n, e⟩ : Q) [fm]⊢* ⟨a, b+n, 0, 0, e+n⟩ := by
  intro n; induction n with
  | zero =>
    intro a b e
    rw [show a+0 = a from by ring, show b+0 = b from by ring, show e+0 = e from by ring]; finish
  | succ n ih =>
    intro a b e
    rw [show a+(n+1) = (a+n)+1 from by ring]
    apply stepStar_trans (step_stepStar (stepD1 (a+n) b n e))
    apply stepStar_trans (ih a (b+1) (e+1))
    rw [show (b+1)+n = b+(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]; finish

/-- Phase E (`R3,R1` super-round repeated): with `c = d = 0`, drain `b` back into
`(a, e)` — each round `a += 3`, `b -= 1`, `e += 1`. -/
theorem phaseE : ∀ n a e, (⟨a+1, n, 0, 0, e⟩ : Q) [fm]⊢* ⟨a+1+3*n, 0, 0, 0, e+n⟩ := by
  intro n; induction n with
  | zero => intro a e; rw [show a+1+3*0 = a+1 from by ring, show e+0 = e from by ring]; finish
  | succ n ih =>
    intro a e
    step fm
    step fm
    apply stepStar_trans (ih (a+3) (e+1))
    rw [show a+3+1+3*n = a+1+3*(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]
    finish

/-- Phase F (`R3` repeated): with `b = c = d = 0`, drain `a` into `c` and `e`. -/
theorem phaseF : ∀ n c e, (⟨n, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+n, 0, e+n⟩ := by
  intro n; induction n with
  | zero => intro c e; rw [show c+0 = c from by ring, show e+0 = e from by ring]; finish
  | succ n ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) (e+1))
    rw [show (c+1)+n = c+(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]; finish

/-- The canonical → canonical macro: `(0,0,C,0,E) ⊢⁺ (0,0,C+4E+1,0,8E)`, written with
`C = C0+1`, `E = E0+1`. The parameter `dd = 2E - C` and the side condition
`2*E0 ≤ 4*C0+2` (i.e. `E ≤ 2C`) make every intermediate register non-negative. -/
theorem macroStep : ∀ C0 E0 dd, 2*E0+1 = dd + C0 → 2*E0 ≤ 4*C0+2 →
    (⟨0, 0, C0+1, 0, E0+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, C0+4*E0+6, 0, 8*E0+8⟩ := by
  intro C0 E0 dd h1 h2
  obtain ⟨aa, haa⟩ : ∃ aa, 3*C0+4 = aa + dd := ⟨3*C0+4-dd, by omega⟩
  obtain ⟨a5, ha5⟩ : ∃ a5, aa = a5 + 1 := ⟨aa-1, by omega⟩
  apply stepStar_stepPlus_stepPlus (phaseA (E0+1) (C0+1) 0)
  rw [show (0:ℕ)+2*(E0+1) = (2*E0+1)+1 from by ring]
  step fm
  step fm
  rw [show 2*E0+1 = dd+C0 from h1]
  apply stepStar_trans (phaseC C0 3 dd 0)
  rw [show 3+1+3*C0 = aa+dd from by omega, show (0:ℕ)+C0 = C0 from by ring]
  apply stepStar_trans (phaseD dd aa 0 C0)
  rw [show (0:ℕ)+dd = dd from by ring, ha5]
  apply stepStar_trans (phaseE dd a5 (C0+dd))
  apply stepStar_trans (phaseF (a5+1+3*dd) 0 ((C0+dd)+dd))
  rw [show (0:ℕ)+(a5+1+3*dd) = C0+4*E0+6 from by omega,
      show ((C0+dd)+dd)+(a5+1+3*dd) = 8*E0+8 from by omega]
  finish

/-- Invariant: a canonical state `(0,0,C,0,E)` with `1 ≤ C`, `1 ≤ E`, `C ≤ 2E`,
`E ≤ 2C`. -/
def P (q : Q) : Prop :=
  ∃ C E, q = (⟨0, 0, C, 0, E⟩ : Q) ∧ 1 ≤ C ∧ 1 ≤ E ∧ C ≤ 2*E ∧ E ≤ 2*C

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨C, E, rfl, hC, hE, hCE, hEC⟩ := hq
  obtain ⟨C0, rfl⟩ : ∃ C0, C = C0+1 := ⟨C-1, by omega⟩
  obtain ⟨E0, rfl⟩ : ∃ E0, E = E0+1 := ⟨E-1, by omega⟩
  obtain ⟨dd, hdd⟩ : ∃ dd, 2*E0+1 = dd + C0 := ⟨2*E0+1-C0, by omega⟩
  refine ⟨⟨0, 0, C0+4*E0+6, 0, 8*E0+8⟩,
    ⟨C0+4*E0+6, 8*E0+8, rfl, by omega, by omega, by omega, by omega⟩,
    macroStep C0 E0 dd hdd (by omega)⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 1, 0, 1⟩ : Q)) (by execute fm 1)
  exact progress_nonhalt P progress ⟨1, 1, rfl, by omega, by omega, by omega, by omega⟩

end Sz23_694_unofficial_198
