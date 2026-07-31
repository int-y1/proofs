import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #353: [4/45, 55/14, 297/2, 7/11, 5/3]

Vector representation:
```
 2 -2 -1  0  0
-1  0  1 -1  1
-1  3  0  0  1
 0  0  0  1 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, b, 0, 0, e)` with `a`, `c`,
`d` empty. Writing `e = 2·f` (the reachable `e` is always even) and `b = n + 2·f + 3`,
every canonical state advances by the clean affine map `(n, f) ↦ (n + 1, 2·f + 1)`, i.e.
`e ↦ 2·e + 2` and `b ↦ n + 2·e + 6`. Since `f` (hence `e`) more than doubles on every
macro-step and never collapses, the machine runs forever; the reachable orbit always
keeps `n < 2·f`, which is preserved by the map.

Each macro-step decomposes into phases:
* **`L1`** (`R4` repeated): drains `e` into `d`.
* A short `R5,R1` opening seeds `(a, c) = (2, 0)`.
* **`P1`** (`R2,R1` rounds): drains the top part of `b` while `d` shrinks, until `b ≤ 1`.
* **`P2`** (`R2` only): with `b ≤ 1`, accumulates `c` while draining the rest of `d`.
* **`D3`** (a base counter of `R1`/`R3` proved by strong induction on `4·a + b + 7·c`):
  drains `c` and then `a`, landing on the next canonical state.

The parity of `n` (which is the parity of `b` at the middle input, since `e` is even)
selects whether `P1` stops `b` at `0` (`P2` with `b = 0`) or at `1` (`P2` with `b = 1`).

Author: Claude
Tokens used: 190956
-/

namespace Sz23_694_unofficial_353

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Pure `R3` drain: with `b`, `c`, `d = 0` (well, `c = d = 0`), all of `a` drains into
`b` and `e`. -/
theorem drainR3 : ∀ a b e, ((a, b, 0, 0, e):Q) [fm]⊢* (0, b+3*a, 0, 0, e+a) := by
  intro a
  induction a with
  | zero => intro b e; rw [show b+3*0=b from by ring, show e+0=e from by ring]; finish
  | succ a ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+3) (e+1))
    rw [show b+3*(a+1) = b+3+3*a from by ring, show e+(a+1) = e+1+a from by ring]
    finish

/-- `R4` drain: with `a = c = 0`, all of `e` moves into `d`. -/
theorem L1 : ∀ E b d, ((0, b, 0, d, E):Q) [fm]⊢* (0, b, 0, d+E, 0) := by
  intro E
  induction E with
  | zero => intro b d; rw [show d+0=d from by ring]; finish
  | succ E ih =>
    intro b d
    step fm
    apply stepStar_trans (ih b (d+1))
    rw [show d+(E+1) = d+1+E from by ring]
    finish

/-- `R2,R1` rounds: each round moves `2` off `b` and `1` off `d`, adding `1` to `a` and
`e`. -/
theorem P1 : ∀ r a b d e, ((a+1, b+2*r, 0, d+r, e):Q) [fm]⊢* (a+1+r, b, 0, d, e+r) := by
  intro r
  induction r with
  | zero => intro a b d e; rw [show b+2*0=b from by ring, show d+0=d from by ring,
      show a+1+0=a+1 from by ring, show e+0=e from by ring]; finish
  | succ r ih =>
    intro a b d e
    rw [show b+2*(r+1) = b+2*r+1+1 from by ring, show d+(r+1) = d+r+1 from by ring,
      show a+1+(r+1) = a+1+1+r from by ring, show e+(r+1) = e+1+r from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a+1) b d (e+1)); finish

/-- `R2` only (fires because `b = 0`): accumulates `c` while draining `d`. -/
theorem P2_0 : ∀ D a c e, ((a+D, 0, c, D, e):Q) [fm]⊢* (a, 0, c+D, 0, e+D) := by
  intro D
  induction D with
  | zero => intro a c e; rw [show a+0=a from by ring, show c+0=c from by ring,
      show e+0=e from by ring]; finish
  | succ D ih =>
    intro a c e
    rw [show a+(D+1) = a+D+1 from by ring, show c+(D+1) = c+1+D from by ring,
      show e+(D+1) = e+1+D from by ring]
    step fm
    apply stepStar_trans (ih a (c+1) (e+1)); finish

/-- `R2` only (fires because `b = 1`): accumulates `c` while draining `d`. -/
theorem P2_1 : ∀ D a c e, ((a+D, 1, c, D, e):Q) [fm]⊢* (a, 1, c+D, 0, e+D) := by
  intro D
  induction D with
  | zero => intro a c e; rw [show a+0=a from by ring, show c+0=c from by ring,
      show e+0=e from by ring]; finish
  | succ D ih =>
    intro a c e
    rw [show a+(D+1) = a+D+1 from by ring, show c+(D+1) = c+1+D from by ring,
      show e+(D+1) = e+1+D from by ring]
    step fm
    apply stepStar_trans (ih a (c+1) (e+1)); finish

/-- The base counter drain (`d = 0`): `R1` fires while `b ≥ 2` (consuming `c`), otherwise
`R3` refuels `b` (consuming `a`). Proved by strong induction on `4·a + b + 7·c`. It clears
`c` and `a`, landing on `(0, 3·a + b + 4·c, 0, 0, a + 2·c + e)`. -/
theorem D3 : ∀ s a b c e, 4*a+b+7*c = s → (a ≥ 1 ∨ c = 0 ∨ b ≥ 2) →
    ((a, b, c, 0, e):Q) [fm]⊢* (0, 3*a+b+4*c, 0, 0, a+2*c+e) := by
  intro s
  induction' s using Nat.strongRecOn with s ih
  intro a b c e hs H
  rcases c with _ | c
  · rw [show 3*a+b+4*0 = b+3*a from by ring, show a+2*0+e = e+a from by ring]
    exact drainR3 a b e
  · rcases b with _ | _ | b
    · rcases a with _ | a
      · exfalso; omega
      · step fm
        apply stepStar_trans (ih (4*a+3+7*(c+1)) (by omega) a 3 (c+1) (e+1) (by ring) (by omega))
        rw [show 3*(a+1)+0+4*(c+1) = 3*a+3+4*(c+1) from by ring,
          show (a+1)+2*(c+1)+e = a+2*(c+1)+(e+1) from by ring]
        finish
    · rcases a with _ | a
      · exfalso; omega
      · step fm
        apply stepStar_trans (ih (4*a+4+7*(c+1)) (by omega) a 4 (c+1) (e+1) (by ring) (by omega))
        rw [show 3*(a+1)+1+4*(c+1) = 3*a+4+4*(c+1) from by ring,
          show (a+1)+2*(c+1)+e = a+2*(c+1)+(e+1) from by ring]
        finish
    · step fm
      apply stepStar_trans (ih (4*(a+2)+b+7*c) (by omega) (a+2) b c e (by ring) (by omega))
      rw [show 3*a+(b+2)+4*(c+1) = 3*(a+2)+b+4*c from by ring,
        show a+2*(c+1)+e = (a+2)+2*c+e from by ring]
      finish

/-- Even-`n` macro-step: `n = 2·m`, `f = m + j + 1`. -/
theorem macroEven : ∀ m j,
    ((0, 4*m+2*j+5, 0, 0, 2*m+2*j+2):Q) [fm]⊢⁺ (0, 6*m+4*j+10, 0, 0, 4*m+4*j+6) := by
  intro m j
  have pL1 := L1 (2*m+2*j+2) (4*m+2*j+5) 0
  rw [show (0:ℕ)+(2*m+2*j+2) = 2*m+2*j+2 from by ring] at pL1
  have pP1 := P1 (2*m+j+1) 1 0 (j+1) 0
  rw [show (1:ℕ)+1 = 2 from rfl, show 0+2*(2*m+j+1) = 4*m+2*j+2 from by ring,
    show (j+1)+(2*m+j+1) = 2*m+2*j+2 from by ring, show 1+1+(2*m+j+1) = 2*m+j+3 from by ring,
    show (0:ℕ)+(2*m+j+1) = 2*m+j+1 from by ring] at pP1
  have pP2 := P2_0 (j+1) (2*m+2) 0 (2*m+j+1)
  rw [show (2*m+2)+(j+1) = 2*m+j+3 from by ring, show (0:ℕ)+(j+1) = j+1 from by ring,
    show (2*m+j+1)+(j+1) = 2*m+2*j+2 from by ring] at pP2
  have pD3 := D3 (4*(2*m+2)+0+7*(j+1)) (2*m+2) 0 (j+1) (2*m+2*j+2) (by ring) (by omega)
  rw [show 3*(2*m+2)+0+4*(j+1) = 6*m+4*j+10 from by ring,
    show (2*m+2)+2*(j+1)+(2*m+2*j+2) = 4*m+4*j+6 from by ring] at pD3
  apply stepStar_stepPlus_stepPlus pL1
  apply step_stepPlus_stepPlus
    (show fm ((0, 4*m+2*j+5, 0, 2*m+2*j+2, 0):Q) = some (0, 4*m+2*j+4, 1, 2*m+2*j+2, 0) from by rfl)
  apply step_stepStar_stepPlus
    (show fm ((0, 4*m+2*j+4, 1, 2*m+2*j+2, 0):Q) = some (2, 4*m+2*j+2, 0, 2*m+2*j+2, 0) from by rfl)
  exact stepStar_trans pP1 (stepStar_trans pP2 pD3)

/-- Odd-`n` macro-step: `n = 2·m + 1`, `f = m + j + 1`. -/
theorem macroOdd : ∀ m j,
    ((0, 4*m+2*j+6, 0, 0, 2*m+2*j+2):Q) [fm]⊢⁺ (0, 6*m+4*j+11, 0, 0, 4*m+4*j+6) := by
  intro m j
  have pL1 := L1 (2*m+2*j+2) (4*m+2*j+6) 0
  rw [show (0:ℕ)+(2*m+2*j+2) = 2*m+2*j+2 from by ring] at pL1
  have pP1 := P1 (2*m+j+1) 1 1 (j+1) 0
  rw [show (1:ℕ)+1 = 2 from rfl, show 1+2*(2*m+j+1) = 4*m+2*j+3 from by ring,
    show (j+1)+(2*m+j+1) = 2*m+2*j+2 from by ring, show 1+1+(2*m+j+1) = 2*m+j+3 from by ring,
    show (0:ℕ)+(2*m+j+1) = 2*m+j+1 from by ring] at pP1
  have pP2 := P2_1 (j+1) (2*m+2) 0 (2*m+j+1)
  rw [show (2*m+2)+(j+1) = 2*m+j+3 from by ring, show (0:ℕ)+(j+1) = j+1 from by ring,
    show (2*m+j+1)+(j+1) = 2*m+2*j+2 from by ring] at pP2
  have pD3 := D3 (4*(2*m+2)+1+7*(j+1)) (2*m+2) 1 (j+1) (2*m+2*j+2) (by ring) (by omega)
  rw [show 3*(2*m+2)+1+4*(j+1) = 6*m+4*j+11 from by ring,
    show (2*m+2)+2*(j+1)+(2*m+2*j+2) = 4*m+4*j+6 from by ring] at pD3
  apply stepStar_stepPlus_stepPlus pL1
  apply step_stepPlus_stepPlus
    (show fm ((0, 4*m+2*j+6, 0, 2*m+2*j+2, 0):Q) = some (0, 4*m+2*j+5, 1, 2*m+2*j+2, 0) from by rfl)
  apply step_stepStar_stepPlus
    (show fm ((0, 4*m+2*j+5, 1, 2*m+2*j+2, 0):Q) = some (2, 4*m+2*j+3, 0, 2*m+2*j+2, 0) from by rfl)
  exact stepStar_trans pP1 (stepStar_trans pP2 pD3)

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 7, 0, 0, 4):Q)) (by execute fm 9)
  apply progress_nonhalt (fm := fm)
    (P := fun q => ∃ n f, q = ((0, n+2*f+3, 0, 0, 2*f):Q) ∧ n < 2*f)
  · rintro q ⟨n, f, rfl, hnf⟩
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
    · subst hm
      have hmf : m < f := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hmf
      subst hj
      refine ⟨(0, 6*m+4*j+10, 0, 0, 4*m+4*j+6), ⟨2*m+1, 2*(m+j+1)+1, ?_, ?_⟩, ?_⟩
      · simp only [Prod.mk.injEq]; refine ⟨trivial, by ring, trivial, trivial, by ring⟩
      · omega
      · have hq : ((0, 2*m+2*(m+j+1)+3, 0, 0, 2*(m+j+1)):Q)
            = (0, 4*m+2*j+5, 0, 0, 2*m+2*j+2) := by
          simp only [Prod.mk.injEq]; refine ⟨trivial, by ring, trivial, trivial, by ring⟩
        rw [hq]; exact macroEven m j
    · subst hm
      have hmf : m < f := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hmf
      subst hj
      refine ⟨(0, 6*m+4*j+11, 0, 0, 4*m+4*j+6), ⟨2*m+2, 2*(m+j+1)+1, ?_, ?_⟩, ?_⟩
      · simp only [Prod.mk.injEq]; refine ⟨trivial, by ring, trivial, trivial, by ring⟩
      · omega
      · have hq : ((0, (2*m+1)+2*(m+j+1)+3, 0, 0, 2*(m+j+1)):Q)
            = (0, 4*m+2*j+6, 0, 0, 2*m+2*j+2) := by
          simp only [Prod.mk.injEq]; refine ⟨trivial, by ring, trivial, trivial, by ring⟩
        rw [hq]; exact macroOdd m j
  · exact ⟨0, 2, rfl, by omega⟩

end Sz23_694_unofficial_353
