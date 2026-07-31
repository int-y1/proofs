import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #583: [8/15, 33/98, 55/2, 49/11, 3/7]

Vector representation:
```
 3 -1 -1  0  0
-1  1  0 -2  1
-1  0  1  0  1
 0  0  0  2 -1
 0  1  0 -1  0
```

This Fractran program doesn't halt.

The orbit closes on the canonical family `(0, 0, c, d, 0)` (registers `a, b, e`
empty), which the seed reaches via `c₀ ⊢ (0,0,1,0,1) ⊢ (0,0,1,2,0)`. Each cycle
loads `d` down with an interleaved engine: R5/R1 seed `a := 3`, an `R2,R1` pair-loop
peels `(c, d)` together, a pure-R2 loop then dumps the leftover `d` into a carry
register `b` (raising `e`), an `R3,R1` loop drains `b` back, an R3 loop drains `a`
into `c`, and finally an R4 loop dumps `e` back into `d`. The net effect is a clean
base-2 odometer `d ↦ 3d+1` (d even) / `d ↦ 3d+3` (d odd) with `c ↦ c + ⌈d/2⌉ + 1`.
The linear invariant `2c ≤ d ≤ 6c` is preserved by both parity macros and keeps
every register large enough for the whole engine to run, so the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 245819
-/

namespace Sz23_694_unofficial_583

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d+2, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Reshape both endpoints of a `⊢*` fact through provable state equalities. -/
theorem reshapeStar {S T S' T' : Q} (h : S [fm]⊢* T) (hs : S' = S) (ht : T = T') :
    S' [fm]⊢* T' := by rw [hs, ← ht]; exact h

/-- Reshape both endpoints of a `⊢⁺` fact through provable state equalities. -/
theorem reshapePlus {S T S' T' : Q} (h : S [fm]⊢⁺ T) (hs : S' = S) (ht : T = T') :
    S' [fm]⊢⁺ T' := by rw [hs, ← ht]; exact h

/-- State equality from componentwise (`omega`-provable) equalities. -/
theorem qeq5 {a b c d e a' b' c' d' e' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') :
    ((a, b, c, d, e) : Q) = ((a', b', c', d', e') : Q) := by
  subst ha hb hc hd he; rfl

/-- Phase 1: `R5,R1` seed `a := 3`, moving one unit of `c` and `d`. -/
theorem phase1 : ∀ c d, ((0, 0, c+1, d+1, 0) : Q) [fm]⊢* ((3, 0, c, d, 0) : Q) := by
  intro c d; step fm; step fm; finish

/-- Phase 2: the `R2,R1` pair-loop peels `(c, d)` together, growing `a` and `e`. -/
theorem peelCD : ∀ n a d e, ((a+1, 0, n, d+2*n, e) : Q) [fm]⊢* ((a+1+2*n, 0, 0, d, e+n) : Q) := by
  intro n
  induction' n with n ih <;> intro a d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show d+2*(n+1) = (d+2*n)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a+2) d (e+1)); ring_nf; finish

/-- Single `R2` step, valid for any (accumulating) carry `b` while `c = 0`. -/
theorem s2step0 : ∀ b a d e, ((a+1, b, 0, d+2, e) : Q) [fm]⊢ ((a, b+1, 0, d, e+1) : Q) := by
  intro b a d e; rcases b with _ | b <;> rfl

/-- Phase 3: the pure-`R2` loop dumps leftover `d` into the carry `b`, raising `e`. -/
theorem accB : ∀ f a b d e, ((a+f, b, 0, d+2*f, e) : Q) [fm]⊢* ((a, b+f, 0, d, e+f) : Q) := by
  intro f
  induction' f with f ih <;> intro a b d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show a+(f+1) = (a+f)+1 from by ring, show d+2*(f+1) = (d+2*f)+2 from by ring]
    apply stepStar_trans (step_stepStar (s2step0 b (a+f) (d+2*f) e))
    apply stepStar_trans (ih a (b+1) d (e+1)); ring_nf; finish

/-- Phase 4 (residual `d = 0`): the `R3,R1` loop drains the carry `b` back into `a`. -/
theorem drainB0 : ∀ f a e, ((a+1, f, 0, 0, e) : Q) [fm]⊢* ((a+1+2*f, 0, 0, 0, e+f) : Q) := by
  intro f
  induction' f with f ih <;> intro a e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm
    apply stepStar_trans (ih (a+2) (e+1)); ring_nf; finish

/-- Phase 4 (residual `d = 1`): same drain with the leftover `d = 1` riding along. -/
theorem drainB1 : ∀ f a e, ((a+1, f, 0, 1, e) : Q) [fm]⊢* ((a+1+2*f, 0, 0, 1, e+f) : Q) := by
  intro f
  induction' f with f ih <;> intro a e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm
    apply stepStar_trans (ih (a+2) (e+1)); ring_nf; finish

/-- Phase 5 (residual `d = 0`): the `R3` loop drains `a` into `c`, raising `e`. -/
theorem drainA0 : ∀ a c e, ((a, 0, c, 0, e) : Q) [fm]⊢* ((0, 0, c+a, 0, e+a) : Q) := by
  intro a
  induction' a with a ih <;> intro c e
  · simp only [Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (c+1) (e+1)); ring_nf; finish

/-- Phase 5 (residual `d = 1`): same drain with the leftover `d = 1` riding along. -/
theorem drainA1 : ∀ a c e, ((a, 0, c, 1, e) : Q) [fm]⊢* ((0, 0, c+a, 1, e+a) : Q) := by
  intro a
  induction' a with a ih <;> intro c e
  · simp only [Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (c+1) (e+1)); ring_nf; finish

/-- Phase 6: the `R4` loop dumps `e` back into `d`, closing the cycle. -/
theorem dumpE : ∀ e c d, ((0, 0, c, d, e) : Q) [fm]⊢* ((0, 0, c, d+2*e, 0) : Q) := by
  intro e
  induction' e with e ih <;> intro c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih c (d+2)); ring_nf; finish

/-- Even macro: `(0,0,c,2k,0) ⊢⁺ (0,0,c+k+1,6k+1,0)`. -/
theorem macroEven (c k : ℕ) (hc : 1 ≤ c) (hck : c ≤ k) (hk : k ≤ 3*c) :
    ((0, 0, c, 2*k, 0) : Q) [fm]⊢⁺ ((0, 0, c+k+1, 6*k+1, 0) : Q) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = c'+1+m := ⟨k-(c'+1), by omega⟩
  obtain ⟨p, hp⟩ : ∃ p, p + m = 2*c'+2 := ⟨2*c'+2-m, by omega⟩
  have h1 : ((0, 0, c'+1, 2*(c'+1+m), 0) : Q) [fm]⊢* ((3, 0, c', 2*c'+2*m+1, 0) : Q) :=
    reshapeStar (phase1 c' (2*c'+2*m+1)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have h2 : ((3, 0, c', 2*c'+2*m+1, 0) : Q) [fm]⊢* ((2*c'+3, 0, 0, 2*m+1, c') : Q) :=
    reshapeStar (peelCD c' 2 (2*m+1) 0) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have h3 : ((2*c'+3, 0, 0, 2*m+1, c') : Q) [fm]⊢* ((p+1, m, 0, 1, c'+m) : Q) :=
    reshapeStar (accB m (p+1) 0 1 c') (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have h4 : ((p+1, m, 0, 1, c'+m) : Q) [fm]⊢* ((p+2*m+1, 0, 0, 1, c'+2*m) : Q) :=
    reshapeStar (drainB1 m p (c'+m)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have h5 : ((p+2*m+1, 0, 0, 1, c'+2*m) : Q) [fm]⊢* ((0, 0, p+2*m+1, 1, c'+p+4*m+1) : Q) :=
    reshapeStar (drainA1 (p+2*m+1) 0 (c'+2*m)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have h6 : ((0, 0, p+2*m+1, 1, c'+p+4*m+1) : Q) [fm]⊢*
      ((0, 0, (c'+1)+(c'+1+m)+1, 6*(c'+1+m)+1, 0) : Q) :=
    reshapeStar (dumpE (c'+p+4*m+1) (p+2*m+1) 1) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have hbody := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))
  exact stepStar_stepPlus hbody (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- Odd macro: `(0,0,c,2k+1,0) ⊢⁺ (0,0,c+k+2,6k+6,0)`. -/
theorem macroOdd (c k : ℕ) (hc : 1 ≤ c) (hck : c ≤ k) (hk : 2*k+1 ≤ 6*c) :
    ((0, 0, c, 2*k+1, 0) : Q) [fm]⊢⁺ ((0, 0, c+k+2, 6*k+6, 0) : Q) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = c'+1+m := ⟨k-(c'+1), by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, q + m = 2*c'+1 := ⟨2*c'+1-m, by omega⟩
  have h1 : ((0, 0, c'+1, 2*(c'+1+m)+1, 0) : Q) [fm]⊢* ((3, 0, c', 2*(c'+1+m), 0) : Q) :=
    reshapeStar (phase1 c' (2*(c'+1+m))) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have h2 : ((3, 0, c', 2*(c'+1+m), 0) : Q) [fm]⊢* ((2*c'+3, 0, 0, 2*m+2, c') : Q) :=
    reshapeStar (peelCD c' 2 (2*m+2) 0) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have h3 : ((2*c'+3, 0, 0, 2*m+2, c') : Q) [fm]⊢* ((q+1, m+1, 0, 0, c'+m+1) : Q) :=
    reshapeStar (accB (m+1) (q+1) 0 0 c') (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have h4 : ((q+1, m+1, 0, 0, c'+m+1) : Q) [fm]⊢* ((q+2*m+3, 0, 0, 0, c'+2*m+2) : Q) :=
    reshapeStar (drainB0 (m+1) q (c'+m+1)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have h5 : ((q+2*m+3, 0, 0, 0, c'+2*m+2) : Q) [fm]⊢* ((0, 0, q+2*m+3, 0, c'+q+4*m+5) : Q) :=
    reshapeStar (drainA0 (q+2*m+3) 0 (c'+2*m+2)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have h6 : ((0, 0, q+2*m+3, 0, c'+q+4*m+5) : Q) [fm]⊢*
      ((0, 0, (c'+1)+(c'+1+m)+2, 6*(c'+1+m)+6, 0) : Q) :=
    reshapeStar (dumpE (c'+q+4*m+5) (q+2*m+3) 0) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega))
  have hbody := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))
  exact stepStar_stepPlus hbody (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 1, 2, 0) : Q))
    (by unfold c₀; step fm; step fm; finish)
  apply progress_nonhalt (fm := fm)
    (P := fun q => ∃ c d, q = ((0, 0, c, d, 0) : Q) ∧ 1 ≤ c ∧ 2*c ≤ d ∧ d ≤ 6*c)
  · intro q hq
    obtain ⟨c, d, rfl, hc, hlo, hhi⟩ := hq
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      exact ⟨_, ⟨c+k+1, 6*k+1, rfl, by omega, by omega, by omega⟩,
        reshapePlus (macroEven c k hc (by omega) (by omega))
          (qeq5 (by omega) (by omega) (by omega) (by omega) (by omega)) rfl⟩
    · subst hk
      exact ⟨_, ⟨c+k+2, 6*k+6, rfl, by omega, by omega, by omega⟩,
        macroOdd c k hc (by omega) (by omega)⟩
  · exact ⟨1, 2, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_583
