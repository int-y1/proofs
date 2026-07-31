import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #671: [9/35, 325/33, 14/3, 121/13, 39/2]

Vector representation:
```
 0  2 -1 -1  0  0
 0 -1  2  0 -1  1
 1 -1  0  1  0  0
 0  0  0  0  2 -1
-1  1  0  0  0  1
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨a+1, 0, 0, f+g, 0, f⟩` with `g < f`
(so the growing register `f` satisfies `f ≤ d ≤ 2f-1`, where `d = f+g`).  From such
a state the machine runs a fixed macro: `R4` pours `f` into `e` (giving `e = 2f`),
one `R5` seeds `b`, then an interleaved `R2,R1,R1` drain empties `d` and `e` into
`c` and `f` (conserving `e + f`, so `f` doubles to `2f+1`), and finally an `R3,R1`
drain followed by a pure `R3` drain empties `c` and `b` back into `a` and `d`.  The
net effect is the clean affine odometer `(a,d,f) ↦ (a+6f, d+2f+1, 2f+1)`, which
preserves `f ≤ d ≤ 2f-1`, so the family is closed and `f` grows without bound.

Author: Claude
Tokens used: 160326
-/

namespace Sz23_694_unofficial_671

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a, b+1, c, d, e+1, f⟩ => some ⟨a, b, c+2, d, e, f+1⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c, d, e+2, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c, d, e, f+1⟩
  | _ => none

/-!
## Phase primitives
-/

/-- `R4` pours `f` into `e` (doubling). -/
theorem phaseA : ∀ f a d e, (⟨a, 0, 0, d, e, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, e+2*f, 0⟩ := by
  intro f; induction' f with f ih <;> intro a d e
  · rw [show e+2*0 = e from by ring]; exists 0
  · step fm
    rw [show e+2*(f+1) = (e+2)+2*f from by ring]
    exact ih a d (e+2)

/-- One interleaved round `R2,R1,R1`, repeated `k` times: drains `2k` from `d` and `k`
from `e` while adding `3k` to `b`, `k` to `f`; keeps a residue `r` in `d`. -/
theorem roundC : ∀ k a b e F r,
    (⟨a, b+1, 0, 2*k+r, e+k, F⟩ : Q) [fm]⊢* ⟨a, b+1+3*k, 0, r, e, F+k⟩ := by
  intro k; induction' k with k ih <;> intro a b e F r
  · rw [show 2*0+r = r from by ring, show e+0 = e from by ring,
        show b+1+3*0 = b+1 from by ring, show F+0 = F from by ring]
    exists 0
  · rw [show 2*(k+1)+r = (2*k+r)+2 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm; step fm; step fm
    rw [show b+4 = (b+3)+1 from by ring, show b+1+3*(k+1) = (b+3)+1+3*k from by ring,
        show F+(k+1) = (F+1)+k from by ring]
    exact ih a (b+3) e (F+1) r

/-- The odd-residue tail `R2,R1`: empties `d = 1`, leaving `c = 1`. -/
theorem oddTail : ∀ a b e F, (⟨a, b+1, 0, 1, e+1, F⟩ : Q) [fm]⊢* ⟨a, b+2, 1, 0, e, F+1⟩ := by
  intro a b e F
  step fm; step fm; finish

/-- A single `R2` firing when `d = 0` (`c` symbolic, so proven by cases). -/
theorem stepR2d0 : ∀ a b c e F,
    (⟨a, b+1, c, 0, e+1, F⟩ : Q) [fm]⊢ ⟨a, b, c+2, 0, e, F+1⟩ := by
  intro a b c e F; rcases c with _ | c <;> rfl

/-- The seeding `R5` step (`d`, `e` symbolic, so proven by cases). -/
theorem stepR5 : ∀ a d e, (⟨a+1, 0, 0, d, e, 0⟩ : Q) [fm]⊢ ⟨a, 1, 0, d, e, 1⟩ := by
  intro a d e; rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- Pure `R2` drain once `d = 0`: pours the rest of `e` into `c` and `f`. -/
theorem betaPure : ∀ m a b c F,
    (⟨a, b+m, c, 0, m, F⟩ : Q) [fm]⊢* ⟨a, b, c+2*m, 0, 0, F+m⟩ := by
  intro m; induction' m with m ih <;> intro a b c F
  · rw [show b+0 = b from by ring, show c+2*0 = c from by ring, show F+0 = F from by ring]
    exists 0
  · have h1 : (⟨a, b+(m+1), c, 0, m+1, F⟩ : Q) [fm]⊢ ⟨a, b+m, c+2, 0, m, F+1⟩ := by
      have := stepR2d0 a (b+m) c m F
      rwa [show (b+m)+1 = b+(m+1) from by ring] at this
    apply stepStar_trans (step_stepStar h1)
    rw [show c+2*(m+1) = (c+2)+2*m from by ring, show F+(m+1) = (F+1)+m from by ring]
    exact ih a b (c+2) (F+1)

/-- `R3,R1` drain of `c`: pours `c` into `a` and `b`. -/
theorem phaseD : ∀ C a b F,
    (⟨a, b+1, C, 0, 0, F⟩ : Q) [fm]⊢* ⟨a+C, b+1+C, 0, 0, 0, F⟩ := by
  intro C; induction' C with C ih <;> intro a b F
  · rw [show a+0 = a from by ring, show b+1+0 = b+1 from by ring]; exists 0
  · step fm; step fm
    rw [show a+(C+1) = (a+1)+C from by ring, show b+1+(C+1) = (b+1)+1+C from by ring,
        show b+2 = (b+1)+1 from by ring]
    exact ih (a+1) (b+1) F

/-- Pure `R3` drain of `b`: pours `b` into `a` and `d`. -/
theorem phaseE : ∀ b a d F,
    (⟨a, b, 0, d, 0, F⟩ : Q) [fm]⊢* ⟨a+b, 0, 0, d+b, 0, F⟩ := by
  intro b; induction' b with b ih <;> intro a d F
  · rw [show a+0 = a from by ring, show d+0 = d from by ring]; exists 0
  · step fm
    rw [show a+(b+1) = (a+1)+b from by ring, show d+(b+1) = (d+1)+b from by ring]
    exact ih (a+1) (d+1) F

/-!
## Macro transition between canonical states
-/

theorem macroStep : ∀ a f g, g < f →
    (⟨a+1, 0, 0, f+g, 0, f⟩ : Q) [fm]⊢⁺ ⟨(a+6*f)+1, 0, 0, (2*f+1)+(f+g), 0, 2*f+1⟩ := by
  intro a f g hg
  have hA : (⟨a+1, 0, 0, f+g, 0, f⟩ : Q) [fm]⊢* ⟨a+1, 0, 0, f+g, 2*f, 0⟩ := by
    have := phaseA f (a+1) (f+g) 0
    rwa [show (0:ℕ)+2*f = 2*f from by ring] at this
  refine stepStar_stepPlus_stepPlus hA ?_
  refine step_stepStar_stepPlus
    (?_ : (⟨a+1, 0, 0, f+g, 2*f, 0⟩ : Q) [fm]⊢ ⟨a, 1, 0, f+g, 2*f, 1⟩) ?_
  · exact stepR5 a (f+g) (2*f)
  · rcases Nat.even_or_odd (f+g) with ⟨k, hk⟩ | ⟨k, hk⟩
    · -- even: f+g = k+k
      have hkf : k < f := by omega
      obtain ⟨s, hs⟩ : ∃ s, 2*f = s + k := ⟨2*f - k, by omega⟩
      obtain ⟨b', hb'⟩ : ∃ b', 1 + 3*k = b' + s := ⟨1 + 3*k - s, by omega⟩
      obtain ⟨b'', hb''⟩ : ∃ b'', b' = b'' + 1 := ⟨b' - 1, by omega⟩
      have hC1 : (⟨a, 1, 0, f+g, 2*f, 1⟩ : Q) [fm]⊢* ⟨a, 1+3*k, 0, 0, s, 1+k⟩ := by
        have hr := roundC k a 0 s 1 0
        rw [show (0:ℕ)+1 = 1 from by ring, show 2*k+0 = f+g from by omega,
            show s+k = 2*f from by omega] at hr
        exact hr
      have hC2 : (⟨a, 1+3*k, 0, 0, s, 1+k⟩ : Q) [fm]⊢* ⟨a, b', 2*s, 0, 0, (1+k)+s⟩ := by
        have hp := betaPure s a b' 0 (1+k)
        rw [show b'+s = 1+3*k from by omega, show (0:ℕ)+2*s = 2*s from by ring] at hp
        exact hp
      have hD : (⟨a, b', 2*s, 0, 0, (1+k)+s⟩ : Q) [fm]⊢*
          ⟨a+2*s, b'+2*s, 0, 0, 0, (1+k)+s⟩ := by
        have hpd := phaseD (2*s) a b'' ((1+k)+s)
        rw [show b''+1 = b' from by omega] at hpd
        exact hpd
      have hE := phaseE (b'+2*s) (a+2*s) 0 ((1+k)+s)
      have hchain := stepStar_trans hC1 (stepStar_trans hC2 (stepStar_trans hD hE))
      rw [show (⟨(a+2*s)+(b'+2*s), 0, 0, 0+(b'+2*s), 0, (1+k)+s⟩ : Q)
            = ⟨(a+6*f)+1, 0, 0, (2*f+1)+(f+g), 0, 2*f+1⟩ from by
              simp only [Prod.mk.injEq, true_and]; omega] at hchain
      exact hchain
    · -- odd: f+g = 2*k+1
      have hkf : k < f := by omega
      obtain ⟨s, hs⟩ : ∃ s, 2*f = s + k := ⟨2*f - k, by omega⟩
      have hC1 : (⟨a, 1, 0, f+g, 2*f, 1⟩ : Q) [fm]⊢* ⟨a, 1+3*k, 0, 1, s, 1+k⟩ := by
        have hr := roundC k a 0 s 1 1
        rw [show (0:ℕ)+1 = 1 from by ring, show 2*k+1 = f+g from by omega,
            show s+k = 2*f from by omega] at hr
        exact hr
      obtain ⟨e0, he0⟩ : ∃ e0, s = e0 + 1 := ⟨s - 1, by omega⟩
      have hT : (⟨a, 1+3*k, 0, 1, s, 1+k⟩ : Q) [fm]⊢* ⟨a, 3*k+2, 1, 0, e0, (1+k)+1⟩ := by
        have ht := oddTail a (3*k) e0 (1+k)
        rw [show 3*k+1 = 1+3*k from by ring, show e0+1 = s from by omega] at ht
        exact ht
      obtain ⟨b', hb'⟩ : ∃ b', 3*k+2 = b' + e0 := ⟨3*k+2 - e0, by omega⟩
      have hC2 : (⟨a, 3*k+2, 1, 0, e0, (1+k)+1⟩ : Q) [fm]⊢*
          ⟨a, b', 1+2*e0, 0, 0, ((1+k)+1)+e0⟩ := by
        have hp := betaPure e0 a b' 1 ((1+k)+1)
        rw [show b'+e0 = 3*k+2 from by omega] at hp
        exact hp
      obtain ⟨b'', hb''⟩ : ∃ b'', b' = b'' + 1 := ⟨b' - 1, by omega⟩
      have hD : (⟨a, b', 1+2*e0, 0, 0, ((1+k)+1)+e0⟩ : Q) [fm]⊢*
          ⟨a+(1+2*e0), b'+(1+2*e0), 0, 0, 0, ((1+k)+1)+e0⟩ := by
        have hpd := phaseD (1+2*e0) a b'' (((1+k)+1)+e0)
        rw [show b''+1 = b' from by omega] at hpd
        exact hpd
      have hE := phaseE (b'+(1+2*e0)) (a+(1+2*e0)) 0 (((1+k)+1)+e0)
      have hchain := stepStar_trans hC1 (stepStar_trans hT (stepStar_trans hC2 (stepStar_trans hD hE)))
      rw [show (⟨(a+(1+2*e0))+(b'+(1+2*e0)), 0, 0, 0+(b'+(1+2*e0)), 0, ((1+k)+1)+e0⟩ : Q)
            = ⟨(a+6*f)+1, 0, 0, (2*f+1)+(f+g), 0, 2*f+1⟩ from by
              simp only [Prod.mk.injEq, true_and]; omega] at hchain
      exact hchain

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨1, 0, 0, 1, 0, 1⟩ : Q)) (by unfold c₀; execute fm 2)
  apply progress_nonhalt (fun q => ∃ A f g, q = (⟨A+1, 0, 0, f+g, 0, f⟩ : Q) ∧ g < f)
  · rintro q ⟨A, f, g, rfl, hg⟩
    exact ⟨_, ⟨A+6*f, 2*f+1, f+g, rfl, by omega⟩, macroStep A f g hg⟩
  · exact ⟨0, 1, 0, rfl, by omega⟩

end Sz23_694_unofficial_671
