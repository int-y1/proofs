import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #564: [77/15, 4/3, 3/154, 35/2, 99/5]

Vector representation:
```
 0 -1 -1  1  1
 2 -1  0  0  0
-1  1  0 -1 -1
-1  0  1  1  0
 0  2 -1  0  1
```

This Fractran program doesn't halt.

This machine is the register-relabel `σ(a,b,c,d,e) = (e,a,b,c,d)` of the proven
non-halting machine #281, but its orbit from `c₀` lands on a different recurrent
family: `C(k,d) = (6k+5, 0, 0, d, 0)`. Each macro runs two halves. In each half an
`R4`-chain empties `a` into `c`/`d` (`(a,0,0,d,0) ⊢* (0,0,a,d+a,0)`), then a
`b`-conversion (`R5`,`R1`,`R1` super-rounds with an `R5`/`R1`/`R2` or `R5`/`R2`/`R2`
tail selected by `c mod 3`) drains `c` into a growing `d` and a counter `e`, and
finally an `R3`/`R2` drain pours `e` back into `a`. Because `a` cycles `≡ 2, 1`
mod 3 the two halves give `a ↦ a+2 ↦ a+6`, returning to the family via
`C(k,d) ⊢⁺ C(k+1, d+8k+7)`, so `d` grows quadratically and the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 81794
-/

namespace Sz23_694_unofficial_564

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- `R4`-chain: each step moves one unit of `a` into `c` and `d`. -/
theorem phase1 : ∀ n c d, (⟨n, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + n, d + n, 0⟩ := by
  intro n; induction n with
  | zero =>
    intro c d
    rw [show c + 0 = c from by ring, show d + 0 = d from by ring]; exists 0
  | succ n ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c + 1) (d + 1))
    rw [show c + 1 + n = c + (n + 1) from by ring,
        show d + 1 + n = d + (n + 1) from by ring]; finish

/-- `b`-conversion super-rounds (`R5`,`R1`,`R1`): each round removes 3 from `c`,
adds 2 to `d` and 3 to `e`. -/
theorem rounds : ∀ m c d e, (⟨0, 0, c + 3 * m, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 2 * m, e + 3 * m⟩ := by
  intro m; induction m with
  | zero =>
    intro c d e
    rw [show c + 3 * 0 = c from by ring, show d + 2 * 0 = d from by ring,
        show e + 3 * 0 = e from by ring]; exists 0
  | succ m ih =>
    intro c d e
    rw [show c + 3 * (m + 1) = c + 3 * m + 3 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih c (d + 2) (e + 3))
    rw [show d + 2 + 2 * m = d + 2 * (m + 1) from by ring,
        show e + 3 + 3 * m = e + 3 * (m + 1) from by ring]; finish

/-- `c ≡ 2 (mod 3)` tail: final `R5`/`R1`/`R2`. -/
theorem tailA : ∀ d e, (⟨0, 0, 2, d, e⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, d + 1, e + 2⟩ := by
  intro d e
  step fm
  step fm
  step fm
  finish

/-- `c ≡ 1 (mod 3)` tail: final `R5`/`R2`/`R2`. -/
theorem tailB : ∀ d e, (⟨0, 0, 1, d, e⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, d, e + 1⟩ := by
  intro d e
  step fm
  step fm
  step fm
  finish

/-- `e`-drain (`R3`/`R2`): each pair moves one unit of `e` into `a`, consuming one `d`. -/
theorem drain : ∀ e d r, (⟨r + 1, 0, 0, d + e, e⟩ : Q) [fm]⊢* ⟨r + 1 + e, 0, 0, d, 0⟩ := by
  intro e; induction e with
  | zero =>
    intro d r
    rw [show d + 0 = d from by ring, show r + 1 + 0 = r + 1 from by ring]; exists 0
  | succ e ih =>
    intro d r
    rw [show d + (e + 1) = d + e + 1 from by ring]
    step fm
    step fm
    apply stepStar_trans (ih d (r + 1))
    rw [show r + 1 + 1 + e = r + 1 + (e + 1) from by ring]; finish

/-- Full canonical macro: `C(k,d) ⊢⁺ C(k+1, d+8k+7)`. -/
theorem macroStep (k d : ℕ) :
    (⟨6 * k + 5, 0, 0, d, 0⟩ : Q) [fm]⊢⁺ ⟨6 * k + 11, 0, 0, d + 8 * k + 7, 0⟩ := by
  -- Half 1: a ≡ 2 (mod 3)
  have h1 : (⟨6 * k + 5, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6 * k + 5, d + (6 * k + 5), 0⟩ := by
    have h := phase1 (6 * k + 5) 0 d
    rwa [show 0 + (6 * k + 5) = 6 * k + 5 from by ring] at h
  have h2 : (⟨0, 0, 6 * k + 5, d + (6 * k + 5), 0⟩ : Q) [fm]⊢*
      ⟨0, 0, 2, d + 10 * k + 7, 6 * k + 3⟩ := by
    have h := rounds (2 * k + 1) 2 (d + (6 * k + 5)) 0
    rwa [show 2 + 3 * (2 * k + 1) = 6 * k + 5 from by ring,
         show d + (6 * k + 5) + 2 * (2 * k + 1) = d + 10 * k + 7 from by ring,
         show 0 + 3 * (2 * k + 1) = 6 * k + 3 from by ring] at h
  have h3 : (⟨0, 0, 2, d + 10 * k + 7, 6 * k + 3⟩ : Q) [fm]⊢⁺
      ⟨2, 0, 0, d + 10 * k + 8, 6 * k + 5⟩ := by
    have h := tailA (d + 10 * k + 7) (6 * k + 3)
    rwa [show d + 10 * k + 7 + 1 = d + 10 * k + 8 from by ring,
         show 6 * k + 3 + 2 = 6 * k + 5 from by ring] at h
  have h4 : (⟨2, 0, 0, d + 10 * k + 8, 6 * k + 5⟩ : Q) [fm]⊢*
      ⟨6 * k + 7, 0, 0, d + 4 * k + 3, 0⟩ := by
    have h := drain (6 * k + 5) (d + 4 * k + 3) 1
    rwa [show d + 4 * k + 3 + (6 * k + 5) = d + 10 * k + 8 from by ring,
         show (1 : ℕ) + 1 = 2 from by ring,
         show 1 + 1 + (6 * k + 5) = 6 * k + 7 from by ring] at h
  -- Half 2: a ≡ 1 (mod 3)
  have h5 : (⟨6 * k + 7, 0, 0, d + 4 * k + 3, 0⟩ : Q) [fm]⊢*
      ⟨0, 0, 6 * k + 7, d + 10 * k + 10, 0⟩ := by
    have h := phase1 (6 * k + 7) 0 (d + 4 * k + 3)
    rwa [show 0 + (6 * k + 7) = 6 * k + 7 from by ring,
         show d + 4 * k + 3 + (6 * k + 7) = d + 10 * k + 10 from by ring] at h
  have h6 : (⟨0, 0, 6 * k + 7, d + 10 * k + 10, 0⟩ : Q) [fm]⊢*
      ⟨0, 0, 1, d + 14 * k + 14, 6 * k + 6⟩ := by
    have h := rounds (2 * k + 2) 1 (d + 10 * k + 10) 0
    rwa [show 1 + 3 * (2 * k + 2) = 6 * k + 7 from by ring,
         show d + 10 * k + 10 + 2 * (2 * k + 2) = d + 14 * k + 14 from by ring,
         show 0 + 3 * (2 * k + 2) = 6 * k + 6 from by ring] at h
  have h7 : (⟨0, 0, 1, d + 14 * k + 14, 6 * k + 6⟩ : Q) [fm]⊢⁺
      ⟨4, 0, 0, d + 14 * k + 14, 6 * k + 7⟩ := by
    have h := tailB (d + 14 * k + 14) (6 * k + 6)
    rwa [show 6 * k + 6 + 1 = 6 * k + 7 from by ring] at h
  have h8 : (⟨4, 0, 0, d + 14 * k + 14, 6 * k + 7⟩ : Q) [fm]⊢*
      ⟨6 * k + 11, 0, 0, d + 8 * k + 7, 0⟩ := by
    have h := drain (6 * k + 7) (d + 8 * k + 7) 3
    rwa [show d + 8 * k + 7 + (6 * k + 7) = d + 14 * k + 14 from by ring,
         show (3 : ℕ) + 1 = 4 from by ring,
         show 3 + 1 + (6 * k + 7) = 6 * k + 11 from by ring] at h
  -- Compose all eight phases
  have post : (⟨2, 0, 0, d + 10 * k + 8, 6 * k + 5⟩ : Q) [fm]⊢*
      ⟨6 * k + 11, 0, 0, d + 8 * k + 7, 0⟩ :=
    stepStar_trans h4 (stepStar_trans h5 (stepStar_trans h6
      (stepStar_trans (stepPlus_stepStar h7) h8)))
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2)
    (stepPlus_stepStar_stepPlus h3 post)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨5, 0, 0, 0, 0⟩) (by execute fm 6)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨6 * p.1 + 5, 0, 0, p.2, 0⟩ : Q)) (0, 0)
  intro p
  obtain ⟨k, d⟩ := p
  refine ⟨(k + 1, d + 8 * k + 7), ?_⟩
  show (⟨6 * k + 5, 0, 0, d, 0⟩ : Q) [fm]⊢⁺
      ⟨6 * (k + 1) + 5, 0, 0, d + 8 * k + 7, 0⟩
  rw [show 6 * (k + 1) + 5 = 6 * k + 11 from by ring]
  exact macroStep k d

end Sz23_694_unofficial_564
