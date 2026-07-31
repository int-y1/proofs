import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #623: [9/10, 49/5, 55/21, 2/11, 135/2]

Vector representation:
```
-1  2 -1  0  0
 0  0 -1  2  0
 0 -1  1 -1  1
 1  0  0  0 -1
-1  3  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine shares its rule set with the proven cluster member #567 up to the
register swap `3 ↔ 4`, but the corresponding fraction/rule order is different, so
the *priority* of the rules is flipped and the induced dynamics are genuinely new
(the conjugacy `fm₆₂₃ ∘ σ = σ ∘ fm₅₆₇` fails as a total map). From `c₀` the orbit
settles (after `464` steps) into the canonical family `C n = (0,0,0,D,D-2)` with
`D = 100·6ⁿ` (only registers `4` and `5` nonzero). Each canonical value maps to the
next by `D ↦ 6D`, so the tracked register grows by a factor of `6` per macro-step and
the orbit escapes to infinity: the program does not halt.

Each macro `C n ⊢⁺ C (n+1)` factors through a secondary state `S(D) = (0,0,0,D+5,2D-3)`
via two half-steps. The first (`P(D) ⊢⁺ S(D)`) drains register `5` into `1` (`R4`),
opens with `R5`, runs an interleaved `R1,R3` sweep transferring register `4`, then an
`R2,R3` sweep, and closes with `R2` — implementing the "digit" map `E ↦ 2E+1`,
`D ↦ D+5`. The second (`S(D) ⊢⁺ P(6D)`) repeats the drain/opening, but here register
`4` empties before register `1`, diverting the orbit through an `R5,R1` doubling sweep
in `(1,2)` and a final `R2,R3` refill that lands on the next canonical `(0,0,0,6D,6D-2)`.
Since `E = D-2` is even and the secondary `E = 2D-3` is odd, the orbit always stays on
the branch that avoids the machine's only halting configuration (a large *even* counter),
making this a parity near-miss that nevertheless provably runs forever.

Author: Claude
Tokens used: 159099
-/

namespace Sz23_694_unofficial_623

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c+1, d, e⟩
  | _ => none

/-- Prove a `Q` tuple equality from componentwise equalities. -/
theorem qeq {a a' b b' c c' d d' e e' : ℕ}
    (ha : a=a') (hb : b=b') (hc : c=c') (hd : d=d') (he : e=e') :
    ((a,b,c,d,e):Q) = (a',b',c',d',e') := by subst ha hb hc hd he; rfl

/-- Reconcile two `Q` tuples that are componentwise equal (linear arithmetic). -/
macro "recon" : tactic =>
  `(tactic| exact qeq (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Cast a `⊢*` fact along tuple equalities. -/
theorem cast_ss {X X' Y Y' : Q} (h : X [fm]⊢* Y) (hx : X' = X) (hy : Y = Y') :
    X' [fm]⊢* Y' := by subst hx; subst hy; exact h

/-- Cast a `⊢⁺` fact along tuple equalities. -/
theorem cast_sp {X X' Y Y' : Q} (h : X [fm]⊢⁺ Y) (hx : X' = X) (hy : Y = Y') :
    X' [fm]⊢⁺ Y' := by subst hx; subst hy; exact h

/-! ## Generic phase lemmas -/

/-- `R4` drain of register `5` into `1` (valid while `b = c = 0`). -/
theorem rdB0 : ∀ k, ∀ a d, ((a,0,0,d,k):Q) [fm]⊢* (a+k,0,0,d,0) := by
  intro k; induction' k with k ih <;> intro a d
  · finish
  · step fm
    apply stepStar_trans (ih (a+1) d); ring_nf; finish

/-- `R4` drain of register `5` into `1` (valid while `c = d = 0`). -/
theorem rdD0 : ∀ k, ∀ a b, ((a,b,0,0,k):Q) [fm]⊢* (a+k,b,0,0,0) := by
  intro k; induction' k with k ih <;> intro a b
  · finish
  · step fm
    apply stepStar_trans (ih (a+1) b); ring_nf; finish

/-- One `R1,R3` round (kept generic in a bare head variable so the match reduces). -/
theorem unit13 (A b d e : ℕ) : ((A+1,b,1,d+1,e):Q) [fm]⊢* (A,b+1,1,d,e+1) := by
  step fm; step fm; finish

/-- Interleaved `R1,R3` sweep transferring register `4` into `2`/`5` (keeps `c = 1`). -/
theorem s13 : ∀ k, ∀ a b d e, ((a+k,b,1,d+k,e):Q) [fm]⊢* (a,b+k,1,d,e+k) := by
  intro k; induction' k with k ih <;> intro a b d e
  · finish
  · refine stepStar_trans (cast_ss (unit13 (a+k) b (d+k) e) (by recon) rfl) ?_
    exact cast_ss (ih a (b+1) d (e+1)) rfl (by recon)

/-- Interleaved `R2,R3` sweep draining register `2` into `4`/`5` (valid while `a = 0`). -/
theorem s23 : ∀ k, ∀ b d e, ((0,b+k,1,d,e):Q) [fm]⊢* (0,b,1,d+k,e+k) := by
  intro k; induction' k with k ih <;> intro b d e
  · finish
  · rw [show b+(k+1) = (b+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih b (d+1) (e+1)); ring_nf; finish

/-- `R5,R1` sweep draining register `1` by `2` while growing `2` by `5` per round. -/
theorem s51 : ∀ k, ∀ a b, ((a+2*k,b,0,0,0):Q) [fm]⊢* (a,b+5*k,0,0,0) := by
  intro k; induction' k with k ih <;> intro a b
  · finish
  · rw [show a+2*(k+1) = (a+2*k)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (b+5)); ring_nf; finish

/-! ## The canonical macro `P(D) ⊢⁺ P(6D)`, with `D = n+10`. -/

theorem bigMacroStar (n : ℕ) :
    ((0,0,0,n+10,n+8):Q) [fm]⊢* (0,0,0,6*n+60,6*n+58) := by
  -- P(D) -> S(D)  (clean "digit" step)
  have h1 : ((0,0,0,n+10,n+8):Q) [fm]⊢* (n+8,0,0,n+10,0) :=
    cast_ss (rdB0 (n+8) 0 (n+10)) (by recon) (by recon)
  have h2 : ((n+8,0,0,n+10,0):Q) [fm]⊢* (n+7,3,1,n+10,0) := by
    step fm; finish
  have h3 : ((n+7,3,1,n+10,0):Q) [fm]⊢* (0,n+10,1,3,n+7) :=
    cast_ss (s13 (n+7) 0 3 3 0) (by recon) (by recon)
  have h4 : ((0,n+10,1,3,n+7):Q) [fm]⊢* (0,0,1,n+13,2*n+17) :=
    cast_ss (s23 (n+10) 0 3 (n+7)) (by recon) (by recon)
  have h5 : ((0,0,1,n+13,2*n+17):Q) [fm]⊢* (0,0,0,n+15,2*n+17) := by
    step fm; finish
  -- S(D) -> P(6D)  (register 4 empties first: doubling detour)
  have h6 : ((0,0,0,n+15,2*n+17):Q) [fm]⊢* (2*n+17,0,0,n+15,0) :=
    cast_ss (rdB0 (2*n+17) 0 (n+15)) (by recon) (by recon)
  have h7 : ((2*n+17,0,0,n+15,0):Q) [fm]⊢* (2*n+16,3,1,n+15,0) := by
    step fm; finish
  have h8 : ((2*n+16,3,1,n+15,0):Q) [fm]⊢* (n+1,n+18,1,0,n+15) :=
    cast_ss (s13 (n+15) (n+1) 3 0 0) (by recon) (by recon)
  have h9 : ((n+1,n+18,1,0,n+15):Q) [fm]⊢* (n,n+20,0,0,n+15) := by
    step fm; finish
  have h10 : ((n,n+20,0,0,n+15):Q) [fm]⊢* (2*n+15,n+20,0,0,0) :=
    cast_ss (rdD0 (n+15) n (n+20)) (by recon) (by recon)
  have h11 : ((2*n+15,n+20,0,0,0):Q) [fm]⊢* (1,6*n+55,0,0,0) :=
    cast_ss (s51 (n+7) 1 (n+20)) (by recon) (by recon)
  have h12 : ((1,6*n+55,0,0,0):Q) [fm]⊢* (0,6*n+58,1,0,0) := by
    step fm; finish
  have h13 : ((0,6*n+58,1,0,0):Q) [fm]⊢* (0,0,1,6*n+58,6*n+58) :=
    cast_ss (s23 (6*n+58) 0 0 0) (by recon) (by recon)
  have h14 : ((0,0,1,6*n+58,6*n+58):Q) [fm]⊢* (0,0,0,6*n+60,6*n+58) := by
    step fm; finish
  apply stepStar_trans h1; apply stepStar_trans h2; apply stepStar_trans h3
  apply stepStar_trans h4; apply stepStar_trans h5; apply stepStar_trans h6
  apply stepStar_trans h7; apply stepStar_trans h8; apply stepStar_trans h9
  apply stepStar_trans h10; apply stepStar_trans h11; apply stepStar_trans h12
  exact stepStar_trans h13 h14

theorem bigMacro (n : ℕ) :
    ((0,0,0,n+10,n+8):Q) [fm]⊢⁺ (0,0,0,6*n+60,6*n+58) := by
  apply stepStar_stepPlus (bigMacroStar n)
  intro h; simp only [Prod.mk.injEq] at h; omega

def C (n : ℕ) : Q := (0, 0, 0, 100 * 6^n, 100 * 6^n - 2)

theorem nonhalt : ¬halts fm c₀ := by
  have boot : c₀ [fm]⊢* ((0,0,0,100,98):Q) := by
    have b1 : c₀ [fm]⊢* ((14,0,0,15,1):Q) := by execute fm 80
    have b2 : ((14,0,0,15,1):Q) [fm]⊢* (15,0,0,20,16) := by execute fm 80
    have b3 : ((15,0,0,20,16):Q) [fm]⊢* (27,30,0,0,0) := by execute fm 80
    have b4 : ((27,30,0,0,0):Q) [fm]⊢* (0,72,0,28,26) := by execute fm 80
    have b5 : ((0,72,0,28,26):Q) [fm]⊢* (0,32,0,68,66) := by execute fm 80
    have b6 : ((0,32,0,68,66):Q) [fm]⊢* (0,0,0,100,98) := by execute fm 64
    exact stepStar_trans b1 (stepStar_trans b2 (stepStar_trans b3
      (stepStar_trans b4 (stepStar_trans b5 b6))))
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,0,100,98):Q)) boot
  apply progress_nonhalt_simple (fm := fm) (C := C) (i₀ := 0)
  intro n
  refine ⟨n+1, ?_⟩
  have hge : 1 ≤ 6^n := Nat.one_le_pow _ _ (by norm_num)
  have hsucc : 100 * 6^(n+1) = 6 * (100 * 6^n) := by rw [pow_succ]; ring
  show ((0,0,0,100*6^n, 100*6^n-2):Q) [fm]⊢⁺ ((0,0,0,100*6^(n+1), 100*6^(n+1)-2):Q)
  exact cast_sp (bigMacro (100*6^n - 10)) (by recon) (by recon)

end Sz23_694_unofficial_623
