import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #309: [4/15, 1/14, 33/2, 7/3, 1875/77]

Vector representation:
```
 2 -1 -1  0  0
-1  0  0 -1  0
-1  1  0  0  1
 0 -1  0  1  0
 0  1  4 -1 -1
```

This Fractran program doesn't halt.

The orbit settles into a canonical family `C(k) = (0,0,0, 6k+5, 10k²+18k+8)` and grows
forever. From a canonical state `(0,0,0,D,E)` (with `D ≢ 0 mod 3`) the machine runs a
drain phase (rule cycle R5,R1,R2,R2 moving `d` into `c` while shrinking `e`), a short
terminal step, then an interleaved climb (R1,R3 alternation) that consumes `c` back into
`a` and `e`, an R3 drain of `a` into `b`, and finally an R4 buildup of `b` into `d`,
landing on the next canonical `(0,0,0,D',E')`. Two such sub-macros (for `D ≡ 2` and
`D ≡ 1 mod 3`) compose to send `C(k) ⊢⁺ C(k+1)`, so the machine never halts. This is the
register permutation `(a,b,c,d,e) ↦ (a,d,b,e,c)` of the proven machine #99, but the
fraction reordering flips rule priority, so the climb phase had to be re-derived.

Author: Claude
Tokens used: 117499
-/

namespace Sz23_694_unofficial_309

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c+4, d, e⟩
  | _ => none

/-- Drain phase: each unit (R5,R1,R2,R2) moves 3 from `d`, 1 from `e`, and adds 3 to `c`. -/
theorem drain_chain : ∀ k c d e,
    (⟨0, 0, c, d+3*k, e+k⟩ : Q) [fm]⊢* ⟨0, 0, c+3*k, d, e⟩ := by
  intro k; induction k with
  | zero => intro c d e; exists 0
  | succ k ih =>
    intro c d e
    rw [show d+3*(k+1) = d+3*k+3 from by ring, show e+(k+1) = e+k+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+3) d e)
    rw [show c+3*(k+1) = c+3+3*k from by ring]; finish

/-- Terminal drain from `d = 2`: R5,R1,R2,R3 adds 3 to `c`, releasing a climb-start. -/
theorem terminalA (c e : ℕ) : (⟨0, 0, c, 2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 1, c+3, 0, e+1⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Terminal drain from `d = 1`: a single R5 adds 4 to `c`, releasing a climb-start. -/
theorem terminalB (c e : ℕ) : (⟨0, 0, c, 1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 1, c+4, 0, e⟩ := by
  step fm; finish

/-- Climb phase: each pair (R1,R3) moves 1 from `c`, adds 1 to `a` and 1 to `e`. -/
theorem climb_pair_chain : ∀ k a c e,
    (⟨a, 1, c+k, 0, e⟩ : Q) [fm]⊢* ⟨a+k, 1, c, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a c e; exists 0
  | succ k ih =>
    intro a c e
    rw [show c+(k+1) = c+k+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a+1) c (e+1))
    rw [show a+1+k = a+(k+1) from by ring, show e+1+k = e+(k+1) from by ring]; finish

/-- `a`-drain: R3 converts `a` into `b`, adding `a` to `e`. -/
theorem a_drain_chain : ∀ a b e,
    (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b+a, 0, 0, e+a⟩ := by
  intro a; induction a with
  | zero => intro b e; exists 0
  | succ a ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+1) (e+1))
    rw [show b+(a+1) = b+1+a from by ring, show e+(a+1) = e+1+a from by ring]; finish

/-- Buildup phase: R4 converts `b` into `d`. -/
theorem buildup_chain : ∀ b d e,
    (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+b, e⟩ := by
  intro b; induction b with
  | zero => intro d e; exists 0
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+1) e)
    rw [show d+(b+1) = d+1+b from by ring]; finish

/-- One canonical sub-step from a `d ≡ 2 (mod 3)` top. -/
theorem macroA (m f : ℕ) :
    (⟨0, 0, 0, 3*m+2, m+1+f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*m+4, 6*m+7+f⟩ := by
  have p1 : (⟨0, 0, 0, 3*m+2, m+1+f⟩ : Q) [fm]⊢* ⟨0, 0, 3*m, 2, f+1⟩ := by
    have h := drain_chain m 0 2 (f+1)
    rw [show (2:ℕ)+3*m = 3*m+2 from by ring, show (f+1)+m = m+1+f from by ring,
        Nat.zero_add] at h
    exact h
  have p2 := terminalA (3*m) f
  have p3 : (⟨0, 1, 3*m+3, 0, f+1⟩ : Q) [fm]⊢* ⟨3*m+3, 1, 0, 0, 3*m+f+4⟩ := by
    have h := climb_pair_chain (3*m+3) 0 0 (f+1)
    rw [Nat.zero_add, show (f+1)+(3*m+3) = 3*m+f+4 from by ring] at h
    exact h
  have p4 : (⟨3*m+3, 1, 0, 0, 3*m+f+4⟩ : Q) [fm]⊢* ⟨0, 3*m+4, 0, 0, 6*m+7+f⟩ := by
    have h := a_drain_chain (3*m+3) 1 (3*m+f+4)
    rw [show 1+(3*m+3) = 3*m+4 from by ring,
        show (3*m+f+4)+(3*m+3) = 6*m+7+f from by ring] at h
    exact h
  have p5 : (⟨0, 3*m+4, 0, 0, 6*m+7+f⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*m+4, 6*m+7+f⟩ := by
    have h := buildup_chain (3*m+4) 0 (6*m+7+f)
    rw [Nat.zero_add] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1
    (stepPlus_stepStar_stepPlus p2 (stepStar_trans p3 (stepStar_trans p4 p5)))

/-- One canonical sub-step from a `d ≡ 1 (mod 3)` top. -/
theorem macroB (m f : ℕ) :
    (⟨0, 0, 0, 3*m+1, m+1+f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*m+5, 6*m+8+f⟩ := by
  have p1 : (⟨0, 0, 0, 3*m+1, m+1+f⟩ : Q) [fm]⊢* ⟨0, 0, 3*m, 1, f+1⟩ := by
    have h := drain_chain m 0 1 (f+1)
    rw [show (1:ℕ)+3*m = 3*m+1 from by ring, show (f+1)+m = m+1+f from by ring,
        Nat.zero_add] at h
    exact h
  have p2 := terminalB (3*m) f
  have p3 : (⟨0, 1, 3*m+4, 0, f⟩ : Q) [fm]⊢* ⟨3*m+4, 1, 0, 0, 3*m+f+4⟩ := by
    have h := climb_pair_chain (3*m+4) 0 0 f
    rw [Nat.zero_add, show f+(3*m+4) = 3*m+f+4 from by ring] at h
    exact h
  have p4 : (⟨3*m+4, 1, 0, 0, 3*m+f+4⟩ : Q) [fm]⊢* ⟨0, 3*m+5, 0, 0, 6*m+8+f⟩ := by
    have h := a_drain_chain (3*m+4) 1 (3*m+f+4)
    rw [show 1+(3*m+4) = 3*m+5 from by ring,
        show (3*m+f+4)+(3*m+4) = 6*m+8+f from by ring] at h
    exact h
  have p5 : (⟨0, 3*m+5, 0, 0, 6*m+8+f⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*m+5, 6*m+8+f⟩ := by
    have h := buildup_chain (3*m+5) 0 (6*m+8+f)
    rw [Nat.zero_add] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1
    (stepPlus_stepStar_stepPlus p2 (stepStar_trans p3 (stepStar_trans p4 p5)))

/-- Two canonical sub-steps map the canonical family to itself. -/
theorem main_trans (k : ℕ) :
    (⟨0, 0, 0, 6*k+5, 10*k*k+18*k+8⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 6*k+11, 10*k*k+38*k+36⟩ := by
  have hA := macroA (2*k+1) (10*k*k+16*k+6)
  have hB := macroB (2*k+2) (10*k*k+26*k+16)
  rw [show 3*(2*k+1)+2 = 6*k+5 from by ring,
      show (2*k+1)+1+(10*k*k+16*k+6) = 10*k*k+18*k+8 from by ring,
      show 3*(2*k+1)+4 = 6*k+7 from by ring,
      show 6*(2*k+1)+7+(10*k*k+16*k+6) = 10*k*k+28*k+19 from by ring] at hA
  rw [show 3*(2*k+2)+1 = 6*k+7 from by ring,
      show (2*k+2)+1+(10*k*k+26*k+16) = 10*k*k+28*k+19 from by ring,
      show 3*(2*k+2)+5 = 6*k+11 from by ring,
      show 6*(2*k+2)+8+(10*k*k+26*k+16) = 10*k*k+38*k+36 from by ring] at hB
  exact stepPlus_trans hA hB

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 0, 5, 8⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun k ↦ ⟨0, 0, 0, 6*k+5, 10*k*k+18*k+8⟩) 0
    intro k
    refine ⟨k+1, ?_⟩
    show (⟨0, 0, 0, 6*k+5, 10*k*k+18*k+8⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 6*(k+1)+5, 10*(k+1)*(k+1)+18*(k+1)+8⟩
    rw [show 6*(k+1)+5 = 6*k+11 from by ring,
        show 10*(k+1)*(k+1)+18*(k+1)+8 = 10*k*k+38*k+36 from by ring]
    exact main_trans k
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 5, 8⟩) (by execute fm 20) key

end Sz23_694_unofficial_309
