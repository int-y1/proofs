import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #352: [4/45, 55/14, 297/2, 7/11, 2/3]

Vector representation:
```
 2 -2 -1  0  0
-1  0  1 -1  1
-1  3  0  0  1
 0  0  0  1 -1
 1 -1  0  0  0
```

This Fractran program doesn't halt.

The reachable orbit is recurrent on the canonical family `C(E,G) = (0, E+2+G, 0, 0, E)`
with `E ≥ G+1`, and the induced map is the clean doubling odometer `(E,G) ↦ (2E+1, G+1)`
(so `E = 2^k−1` and `G = k−1` grow without bound). Each canonical step first pours `E`
from register `e` into `d` (`R4`), fires one `R5`, then drains `d` through interleaved
`(R2,R1)` "rounds" that peel `2` off `b` per unit while shifting mass into `a` and `c`;
once `b` is spent the remaining `d` drains by `R2` alone, after which a `c`-draining
sub-odometer of `R3`/`R1` (`R1` when `b ≥ 2`, else `R3` refills `b`) followed by an `R3`
tail lands exactly on the next canonical state. The totals are forced by the two conserved
quantities `a+b−3d−2e` and (post-`R5`) `a+2c+2d+e`, which pin `E' = 2E+1` and
`B' = B+E+2`. Since `E` strictly increases and the only halting configurations require a
depleted state never revisited, the machine runs forever.

Author: Claude
Tokens used: 200177
-/

namespace Sz23_694_unofficial_352

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Kickoff `R5` step: since `R1` sits above `R5`, split `b` so the match reduces. -/
theorem r5step (b d : ℕ) : ((0, b + 1, 0, d, 0) : Q) [fm]⊢* (1, b, 0, d, 0) := by
  rcases b with _ | b <;> (step fm; finish)

/-- Phase A (`R4` chain): move all of `e` into `d`. -/
theorem phaseA : ∀ n d b, ((0, b, 0, d, n) : Q) [fm]⊢* (0, b, 0, d + n, 0) := by
  intro n; induction n with
  | zero => intro d b; rw [show d + 0 = d from by ring]; finish
  | succ n ih =>
    intro d b
    step fm
    have h := ih (d + 1) b
    rw [show d + (n + 1) = (d + 1) + n from by ring]
    exact h

/-- One `(R2,R1)` round: peels `2` off `b`, consumes `1` of `d`, adds `1` to `a` and `e`. -/
theorem roundChain : ∀ k a b d e,
    ((a + 1, b + 2 * k, 0, d + k, e) : Q) [fm]⊢* (a + 1 + k, b, 0, d, e + k) := by
  intro k; induction k with
  | zero =>
    intro a b d e
    rw [show b + 2 * 0 = b from by ring, show d + 0 = d from by ring,
        show a + 1 + 0 = a + 1 from by ring, show e + 0 = e from by ring]
    finish
  | succ k ih =>
    intro a b d e
    rw [show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring,
        show d + (k + 1) = (d + k) + 1 from by ring]
    step fm
    step fm
    have h := ih (a + 1) b d (e + 1)
    rw [show a + 1 + (k + 1) = (a + 1) + 1 + k from by ring,
        show e + (k + 1) = (e + 1) + k from by ring]
    exact h

/-- `d`-drain with `b = 0` (pure `R2`): moves all of `d` into `c` and `e`. -/
theorem dDrain0 : ∀ m a c e, ((a + m, 0, c, m, e) : Q) [fm]⊢* (a, 0, c + m, 0, e + m) := by
  intro m; induction m with
  | zero =>
    intro a c e
    rw [show a + 0 = a from by ring, show c + 0 = c from by ring, show e + 0 = e from by ring]
    finish
  | succ m ih =>
    intro a c e
    rw [show a + (m + 1) = (a + m) + 1 from by ring]
    step fm
    have h := ih a (c + 1) (e + 1)
    rw [show c + (m + 1) = (c + 1) + m from by ring, show e + (m + 1) = (e + 1) + m from by ring]
    exact h

/-- `d`-drain with `b = 1` (pure `R2`). -/
theorem dDrain1 : ∀ m a c e, ((a + m, 1, c, m, e) : Q) [fm]⊢* (a, 1, c + m, 0, e + m) := by
  intro m; induction m with
  | zero =>
    intro a c e
    rw [show a + 0 = a from by ring, show c + 0 = c from by ring, show e + 0 = e from by ring]
    finish
  | succ m ih =>
    intro a c e
    rw [show a + (m + 1) = (a + m) + 1 from by ring]
    step fm
    have h := ih a (c + 1) (e + 1)
    rw [show c + (m + 1) = (c + 1) + m from by ring, show e + (m + 1) = (e + 1) + m from by ring]
    exact h

/-- `a`-drain (pure `R3`): drains all of `a` into `b` and `e`. -/
theorem aDrain : ∀ a b e, ((a, b, 0, 0, e) : Q) [fm]⊢* (0, b + 3 * a, 0, 0, e + a) := by
  intro a; induction a with
  | zero => intro b e; rw [show b + 3 * 0 = b from by ring, show e + 0 = e from by ring]; finish
  | succ a ih =>
    intro b e
    step fm
    have h := ih (b + 3) (e + 1)
    rw [show b + 3 * (a + 1) = (b + 3) + 3 * a from by ring,
        show e + (a + 1) = (e + 1) + a from by ring]
    exact h

/-- Phase D: the `c`-draining sub-odometer (`d = 0`). While `c > 0` it fires `R1` when
`b ≥ 2` and otherwise refills `b` with `R3`; the invariant `c = 0 ∨ 2a+b ≥ 2` guarantees
it never gets stuck, and it terminates at the next canonical `b`/`e` totals. -/
theorem phaseD : ∀ M a b c e, a + 3 * c = M → (c = 0 ∨ 2 * a + b ≥ 2) →
    ((a, b, c, 0, e) : Q) [fm]⊢* (0, 3 * a + b + 4 * c, 0, 0, a + 2 * c + e) := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b c e hM hinv
  rcases c with _ | c'
  · have h := aDrain a b e
    rw [show 3 * a + b + 4 * 0 = b + 3 * a from by ring, show a + 2 * 0 + e = e + a from by ring]
    exact h
  · have hb : 2 * a + b ≥ 2 := by rcases hinv with h | h <;> omega
    rcases b with _ | _ | b''
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      step fm
      have h := ih (a' + 3 * (c' + 1)) (by omega) a' 3 (c' + 1) (e + 1) (by ring) (by right; omega)
      rw [show 3 * (a' + 1) + 0 + 4 * (c' + 1) = 3 * a' + 3 + 4 * (c' + 1) from by ring,
          show (a' + 1) + 2 * (c' + 1) + e = a' + 2 * (c' + 1) + (e + 1) from by ring]
      exact h
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      step fm
      have h := ih (a' + 3 * (c' + 1)) (by omega) a' 4 (c' + 1) (e + 1) (by ring) (by right; omega)
      rw [show 3 * (a' + 1) + 1 + 4 * (c' + 1) = 3 * a' + 4 + 4 * (c' + 1) from by ring,
          show (a' + 1) + 2 * (c' + 1) + e = a' + 2 * (c' + 1) + (e + 1) from by ring]
      exact h
    · step fm
      have h := ih ((a + 2) + 3 * c') (by omega) (a + 2) b'' c' e (by ring) (by right; omega)
      rw [show 3 * a + (b'' + 2) + 4 * (c' + 1) = 3 * (a + 2) + b'' + 4 * c' from by ring,
          show a + 2 * (c' + 1) + e = (a + 2) + 2 * c' + e from by ring]
      exact h

/-- The doubling macro `C(E,G) ⊢⁺ C(2E+1, G+1)` for `E ≥ G+1`. -/
theorem main_trans (E G : ℕ) (hEG : G + 1 ≤ E) :
    ((0, E + 2 + G, 0, 0, E) : Q) [fm]⊢⁺ (0, 2 * E + G + 4, 0, 0, 2 * E + 1) := by
  have hA : ((0, E + 2 + G, 0, 0, E) : Q) [fm]⊢* (0, E + 2 + G, 0, E, 0) := by
    have h := phaseA E 0 (E + 2 + G)
    rw [show (0 : ℕ) + E = E from by ring] at h; exact h
  have hK : ((0, E + 2 + G, 0, E, 0) : Q) [fm]⊢* (1, E + 1 + G, 0, E, 0) := by
    rw [show E + 2 + G = (E + 1 + G) + 1 from by ring]
    exact r5step (E + 1 + G) E
  obtain ⟨k, hk⟩ : ∃ k, E + 1 + G = 2 * k ∨ E + 1 + G = 2 * k + 1 :=
    ⟨(E + 1 + G) / 2, by omega⟩
  rcases hk with hk | hk
  · obtain ⟨m, hm⟩ : ∃ m, E = k + m := ⟨E - k, by omega⟩
    rw [hk] at hK
    have hR : ((1, 2 * k, 0, E, 0) : Q) [fm]⊢* (1 + k, 0, 0, m, k) := by
      have h := roundChain k 0 0 m 0
      simp only [Nat.zero_add] at h
      rw [show m + k = E from by omega] at h
      exact h
    obtain ⟨a₂, ha₂⟩ : ∃ a₂, 1 + k = a₂ + m := ⟨1 + k - m, by omega⟩
    have hD : ((1 + k, 0, 0, m, k) : Q) [fm]⊢* (a₂, 0, m, 0, k + m) := by
      have h := dDrain0 m a₂ 0 k
      rw [← ha₂] at h
      simp only [Nat.zero_add] at h
      exact h
    have hP : ((a₂, 0, m, 0, k + m) : Q) [fm]⊢* (0, 2 * E + G + 4, 0, 0, 2 * E + 1) := by
      have h := phaseD (a₂ + 3 * m) a₂ 0 m (k + m) rfl (by right; omega)
      rw [show 3 * a₂ + 0 + 4 * m = 2 * E + G + 4 from by omega,
          show a₂ + 2 * m + (k + m) = 2 * E + 1 from by omega] at h
      exact h
    exact stepStar_stepPlus
      (stepStar_trans hA (stepStar_trans hK (stepStar_trans hR (stepStar_trans hD hP))))
      (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · obtain ⟨m, hm⟩ : ∃ m, E = k + m := ⟨E - k, by omega⟩
    rw [hk] at hK
    have hR : ((1, 2 * k + 1, 0, E, 0) : Q) [fm]⊢* (1 + k, 1, 0, m, k) := by
      have h := roundChain k 0 1 m 0
      simp only [Nat.zero_add] at h
      rw [show m + k = E from by omega, show (1 : ℕ) + 2 * k = 2 * k + 1 from by ring] at h
      exact h
    obtain ⟨a₂, ha₂⟩ : ∃ a₂, 1 + k = a₂ + m := ⟨1 + k - m, by omega⟩
    have hD : ((1 + k, 1, 0, m, k) : Q) [fm]⊢* (a₂, 1, m, 0, k + m) := by
      have h := dDrain1 m a₂ 0 k
      rw [← ha₂] at h
      simp only [Nat.zero_add] at h
      exact h
    have hP : ((a₂, 1, m, 0, k + m) : Q) [fm]⊢* (0, 2 * E + G + 4, 0, 0, 2 * E + 1) := by
      have h := phaseD (a₂ + 3 * m) a₂ 1 m (k + m) rfl (by right; omega)
      rw [show 3 * a₂ + 1 + 4 * m = 2 * E + G + 4 from by omega,
          show a₂ + 2 * m + (k + m) = 2 * E + 1 from by omega] at h
      exact h
    exact stepStar_stepPlus
      (stepStar_trans hA (stepStar_trans hK (stepStar_trans hR (stepStar_trans hD hP))))
      (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0, 3, 0, 0, 1)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ E G, q = ((0, E + 2 + G, 0, 0, E) : Q) ∧ G + 1 ≤ E)
  · intro q hq
    obtain ⟨E, G, hq, hEG⟩ := hq
    subst hq
    refine ⟨(0, (2 * E + 1) + 2 + (G + 1), 0, 0, 2 * E + 1), ⟨2 * E + 1, G + 1, rfl, by omega⟩, ?_⟩
    rw [show (2 * E + 1) + 2 + (G + 1) = 2 * E + G + 4 from by ring]
    exact main_trans E G hEG
  · exact ⟨1, 0, rfl, by omega⟩

end Sz23_694_unofficial_352
