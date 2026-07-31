import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #293: [35/6, 56/55, 77/2, 3/7, 4/11]

Vector representation:
```
-1 -1  1  1  0
 3  0 -1  1 -1
-1  0  0  1  1
 0  1  0 -1  0
 2  0  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit returns to the canonical family `(0,0,0,n,m)` (only registers
`d,e` nonzero), and one macro-step maps `(n,m) ⊢⁺ (4n+2, m+n+1)`. Each macro
drains `d` into `b` (`R4`), fires `R5`, then runs a `b`-drain built from
"super-rounds" (`R2,R1,R1,R1`, each consuming `3` of `b` and `1` of `e` while
producing `2` of `c` and `4` of `d`), whose tail depends on `n mod 3`, and finally
a combined `R2/R3` drain of `c` and `a` into `d,e`. The invariant `n+2 ≤ 3m` is
preserved (`n'+2 = 4n+4 ≤ 3m+3n+3 = 3m'`), so the counter never runs out and the
machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 143299
-/

namespace Sz23_694_unofficial_293

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+3, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- Phase 1 (`R4`): drain register `d` into register `b`. -/
theorem drainD : ∀ D b m, (⟨0, b, 0, D, m⟩ : Q) [fm]⊢* ⟨0, b + D, 0, 0, m⟩ := by
  intro D; induction D with
  | zero => intro b m; rw [show b + 0 = b from by ring]; exists 0
  | succ D ih =>
    intro b m
    step fm
    apply stepStar_trans (ih (b + 1) m)
    rw [show (b + 1) + D = b + (D + 1) from by ring]; finish

/-- Opening two `R1` steps after the `R5`. -/
theorem open2 : ∀ b e, (⟨2, b + 2, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b, 2, 2, e⟩ := by
  intro b e
  step fm; step fm; finish

/-- One super-round `R2,R1,R1,R1`: removes `3` from `b` and `1` from `e`, adds `2`
to `c` and `4` to `d`. -/
theorem sr1 : ∀ b c d e, (⟨0, b + 3, c + 1, d, e + 1⟩ : Q) [fm]⊢* ⟨0, b, c + 3, d + 4, e⟩ := by
  intro b c d e
  step fm; step fm; step fm; step fm
  rw [show c + 3 = c + 1 + 1 + 1 from by ring, show d + 4 = d + 1 + 1 + 1 + 1 from by ring]
  finish

/-- `j` super-rounds chained together. -/
theorem srun : ∀ j b c d e,
    (⟨0, 3 * j + b, c + 1, d, e + j⟩ : Q) [fm]⊢* ⟨0, b, c + 1 + 2 * j, d + 4 * j, e⟩ := by
  intro j; induction j with
  | zero =>
    intro b c d e
    rw [show 3 * 0 + b = b from by ring, show c + 1 + 2 * 0 = c + 1 from by ring,
        show d + 4 * 0 = d from by ring, show e + 0 = e from by ring]
    exists 0
  | succ j ih =>
    intro b c d e
    rw [show 3 * (j + 1) + b = (3 * j + b) + 3 from by ring,
        show e + (j + 1) = (e + j) + 1 from by ring]
    apply stepStar_trans (sr1 (3 * j + b) c d (e + j))
    rw [show c + 3 = (c + 2) + 1 from by ring]
    apply stepStar_trans (ih b (c + 2) (d + 4) e)
    rw [show (c + 2) + 1 + 2 * j = c + 1 + 2 * (j + 1) from by ring,
        show (d + 4) + 4 * j = d + 4 * (j + 1) from by ring]
    finish

/-- Combined drain (`R2`/`R3`): drains `c` (into `a,d`, using `e`) and then `a`
(into `d,e`), landing on a canonical `(0,0,0,·,·)`. Provable as long as the counter
never hits zero while `c` remains, i.e. `c = 0 ∨ 1 ≤ a + e`. -/
theorem cd : ∀ M a c d e, a + 4 * c = M → (c = 0 ∨ 1 ≤ a + e) →
    (⟨a, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + a + 4 * c, e + a + 2 * c⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M IH
  intro a c d e hM hpre
  rcases c with _ | c'
  · -- c = 0
    rcases a with _ | a'
    · -- a = 0, c = 0 : done
      rw [show d + 0 + 4 * 0 = d from by ring, show e + 0 + 2 * 0 = e from by ring]
      exists 0
    · -- a = a'+1, c = 0 : R3
      step fm
      have h := IH (a' + 4 * 0) (by omega) a' 0 (d + 1) (e + 1) rfl (by omega)
      apply stepStar_trans h
      rw [show (d + 1) + a' + 4 * 0 = d + (a' + 1) + 4 * 0 from by ring,
          show (e + 1) + a' + 2 * 0 = e + (a' + 1) + 2 * 0 from by ring]
      finish
  · -- c = c'+1
    rcases e with _ | e'
    · -- e = 0 : need a ≥ 1 (from hpre)
      have ha : 1 ≤ a := by omega
      rcases a with _ | a'
      · omega
      · -- R3
        step fm
        have h := IH (a' + 4 * (c' + 1)) (by omega) a' (c' + 1) (d + 1) 1 rfl (by omega)
        apply stepStar_trans h
        rw [show (d + 1) + a' + 4 * (c' + 1) = d + (a' + 1) + 4 * (c' + 1) from by ring,
            show (1 : ℕ) + a' + 2 * (c' + 1) = 0 + (a' + 1) + 2 * (c' + 1) from by ring]
        finish
    · -- e = e'+1 : R2
      step fm
      have h := IH ((a + 3) + 4 * c') (by omega) (a + 3) c' (d + 1) e' rfl (by omega)
      apply stepStar_trans h
      rw [show (d + 1) + (a + 3) + 4 * c' = d + a + 4 * (c' + 1) from by ring,
          show e' + (a + 3) + 2 * c' = (e' + 1) + a + 2 * (c' + 1) from by ring]
      finish

/-- The macro-step on the canonical family. -/
theorem mainStep : ∀ n m, 2 ≤ n → n + 2 ≤ 3 * m →
    (⟨0, 0, 0, n, m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4 * n + 2, m + n + 1⟩ := by
  intro n m hn hm
  obtain ⟨k, r, hn3, hr⟩ : ∃ k r, n = 3 * k + r + 2 ∧ r < 3 :=
    ⟨(n - 2) / 3, (n - 2) % 3, by omega, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g, m = k + 2 + g := ⟨m - k - 2, by omega⟩
  subst hn3 hg
  -- phase 1 : drain d into b
  have h1 : (⟨0, 0, 0, 3 * k + r + 2, k + 2 + g⟩ : Q) [fm]⊢* ⟨0, 3 * k + r + 2, 0, 0, k + 2 + g⟩ := by
    have h := drainD (3 * k + r + 2) 0 (k + 2 + g)
    rwa [show 0 + (3 * k + r + 2) = 3 * k + r + 2 from by ring] at h
  -- R5
  have h2 : (⟨0, 3 * k + r + 2, 0, 0, k + 2 + g⟩ : Q) [fm]⊢⁺ ⟨2, 3 * k + r + 2, 0, 0, k + 1 + g⟩ := by
    rw [show k + 2 + g = (k + 1 + g) + 1 from by ring]
    exact step_stepPlus rfl
  -- open2
  have h3 : (⟨2, 3 * k + r + 2, 0, 0, k + 1 + g⟩ : Q) [fm]⊢* ⟨0, 3 * k + r, 2, 2, k + 1 + g⟩ :=
    open2 (3 * k + r) (k + 1 + g)
  -- super-rounds
  have h4 : (⟨0, 3 * k + r, 2, 2, k + 1 + g⟩ : Q) [fm]⊢* ⟨0, r, 2 + 2 * k, 2 + 4 * k, g + 1⟩ := by
    have h := srun k r 1 2 (g + 1)
    rw [show (g + 1) + k = k + 1 + g from by ring, show (1 : ℕ) + 1 + 2 * k = 2 + 2 * k from by ring,
        show (1 : ℕ) + 1 = 2 from by ring] at h
    exact h
  interval_cases r
  · -- r = 0
    have h5 : (⟨0, 0, 2 + 2 * k, 2 + 4 * k, g + 1⟩ : Q) [fm]⊢*
        ⟨0, 0, 0, 4 * (3 * k + 0 + 2) + 2, (k + 2 + g) + (3 * k + 0 + 2) + 1⟩ := by
      have h := cd (0 + 4 * (2 + 2 * k)) 0 (2 + 2 * k) (2 + 4 * k) (g + 1) rfl (by omega)
      rw [show (2 + 4 * k) + 0 + 4 * (2 + 2 * k) = 4 * (3 * k + 0 + 2) + 2 from by ring,
          show (g + 1) + 0 + 2 * (2 + 2 * k) = (k + 2 + g) + (3 * k + 0 + 2) + 1 from by ring] at h
      exact h
    exact stepStar_stepPlus_stepPlus h1
      (stepPlus_stepStar_stepPlus h2 (stepStar_trans h3 (stepStar_trans h4 h5)))
  · -- r = 1
    have hR2 : (⟨0, 1, 2 + 2 * k, 2 + 4 * k, g + 1⟩ : Q) [fm]⊢* ⟨3, 1, 1 + 2 * k, 3 + 4 * k, g⟩ := by
      rw [show 2 + 2 * k = (1 + 2 * k) + 1 from by ring]
      step fm
      rw [show 2 + 4 * k + 1 = 3 + 4 * k from by ring]; finish
    have hR1 : (⟨3, 1, 1 + 2 * k, 3 + 4 * k, g⟩ : Q) [fm]⊢* ⟨2, 0, 2 + 2 * k, 4 + 4 * k, g⟩ := by
      step fm
      rw [show 1 + 2 * k + 1 = 2 + 2 * k from by ring, show 3 + 4 * k + 1 = 4 + 4 * k from by ring]
      finish
    have h5 : (⟨2, 0, 2 + 2 * k, 4 + 4 * k, g⟩ : Q) [fm]⊢*
        ⟨0, 0, 0, 4 * (3 * k + 1 + 2) + 2, (k + 2 + g) + (3 * k + 1 + 2) + 1⟩ := by
      have h := cd (2 + 4 * (2 + 2 * k)) 2 (2 + 2 * k) (4 + 4 * k) g rfl (by omega)
      rw [show (4 + 4 * k) + 2 + 4 * (2 + 2 * k) = 4 * (3 * k + 1 + 2) + 2 from by ring,
          show g + 2 + 2 * (2 + 2 * k) = (k + 2 + g) + (3 * k + 1 + 2) + 1 from by ring] at h
      exact h
    exact stepStar_stepPlus_stepPlus h1
      (stepPlus_stepStar_stepPlus h2
        (stepStar_trans h3 (stepStar_trans h4 (stepStar_trans hR2 (stepStar_trans hR1 h5)))))
  · -- r = 2
    have hR2 : (⟨0, 2, 2 + 2 * k, 2 + 4 * k, g + 1⟩ : Q) [fm]⊢* ⟨3, 2, 1 + 2 * k, 3 + 4 * k, g⟩ := by
      rw [show 2 + 2 * k = (1 + 2 * k) + 1 from by ring]
      step fm
      rw [show 2 + 4 * k + 1 = 3 + 4 * k from by ring]; finish
    have hR1a : (⟨3, 2, 1 + 2 * k, 3 + 4 * k, g⟩ : Q) [fm]⊢* ⟨2, 1, 2 + 2 * k, 4 + 4 * k, g⟩ := by
      step fm
      rw [show 1 + 2 * k + 1 = 2 + 2 * k from by ring, show 3 + 4 * k + 1 = 4 + 4 * k from by ring]
      finish
    have hR1b : (⟨2, 1, 2 + 2 * k, 4 + 4 * k, g⟩ : Q) [fm]⊢* ⟨1, 0, 3 + 2 * k, 5 + 4 * k, g⟩ := by
      step fm
      rw [show 2 + 2 * k + 1 = 3 + 2 * k from by ring, show 4 + 4 * k + 1 = 5 + 4 * k from by ring]
      finish
    have h5 : (⟨1, 0, 3 + 2 * k, 5 + 4 * k, g⟩ : Q) [fm]⊢*
        ⟨0, 0, 0, 4 * (3 * k + 2 + 2) + 2, (k + 2 + g) + (3 * k + 2 + 2) + 1⟩ := by
      have h := cd (1 + 4 * (3 + 2 * k)) 1 (3 + 2 * k) (5 + 4 * k) g rfl (by omega)
      rw [show (5 + 4 * k) + 1 + 4 * (3 + 2 * k) = 4 * (3 * k + 2 + 2) + 2 from by ring,
          show g + 1 + 2 * (3 + 2 * k) = (k + 2 + g) + (3 * k + 2 + 2) + 1 from by ring] at h
      exact h
    exact stepStar_stepPlus_stepPlus h1
      (stepPlus_stepStar_stepPlus h2
        (stepStar_trans h3
          (stepStar_trans h4 (stepStar_trans hR2 (stepStar_trans hR1a (stepStar_trans hR1b h5))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 6, 3⟩) (by execute fm 9)
  apply progress_nonhalt (P := fun q ↦ ∃ n m, q = (⟨0, 0, 0, n, m⟩ : Q) ∧ 2 ≤ n ∧ n + 2 ≤ 3 * m)
  · rintro c ⟨n, m, rfl, hn, hm⟩
    exact ⟨⟨0, 0, 0, 4 * n + 2, m + n + 1⟩, ⟨4 * n + 2, m + n + 1, rfl, by omega, by omega⟩,
      mainStep n m hn hm⟩
  · exact ⟨6, 3, rfl, by omega, by omega⟩

end Sz23_694_unofficial_293
