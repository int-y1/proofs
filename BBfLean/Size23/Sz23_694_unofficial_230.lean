import BBfLean.FM

/-!
# sz23_694_unofficial #230: [2/15, 99/14, 17875/2, 7/11, 3/13]

Vector representation:
```
 1 -1 -1  0  0  0
-1  2  0 -1  1  0
-1  0  3  0  1  1
 0  0  0  1 -1  0
 0  1  0  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into the canonical family
`C(e,g,h) = (0, 0, e+1+g, 0, e, h+1)` (registers `a b c d e f`), which is closed
under a clean doubling macro `C(e,g,h) ⊢⁺ C(2e+1, g+1, h+e)`. Concretely the size
register `e` follows `e ↦ 2e+1` (values `2ⁿ-1`), while `c` and `f` track it affinely.
Each macro first drains `e` into `d` (rule `7/11`), then performs one interleaved
coupled drain of `c` and `d` that rebuilds `c`, doubles `e` and grows `f`. The coupled
drain is proven by strong induction on the measure `a + 2b + 4d`, using the linear
monovariant `a + c - d ≥ 1` (preserved and never letting `c` run out before `d`) and
the fact that `a = b = 0` forces `d = 0`, so every non-terminal state fires a rule.

Author: Claude (Opus 4.8)
Tokens used: 171644
-/

namespace Sz23_694_unofficial_230

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d, e, f⟩
  | ⟨a+1, b, c, d+1, e, f⟩ => some ⟨a, b+2, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+3, d, e+1, f+1⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-- Canonical family. -/
def Cf : ℕ × ℕ × ℕ → Q := fun ⟨e, g, h⟩ => (0, 0, e + 1 + g, 0, e, h + 1)

/-- Phase 1: drain register `e` into `d` via rule `7/11`. -/
theorem phase1 : ∀ E c d f, ((0, 0, c, d, E, f) : Q) [fm]⊢* (0, 0, c, d + E, 0, f) := by
  intro E
  induction E with
  | zero => intro c d f; exists 0
  | succ E ih =>
    intro c d f
    step fm
    rw [show d + (E + 1) = (d + 1) + E from by omega]
    exact ih c (d + 1) f

/-- The coupled `c`/`d` drain (rules `2/15`, `99/14`, `17875/2`), proven by strong
induction on the measure `a + 2b + 4d`. -/
theorem drain : ∀ M a b c d e f C' E' F', a + 2 * b + 4 * d = M →
    d + 1 ≤ a + c → ¬(a = 0 ∧ b = 0 ∧ 0 < d) →
    C' = 3 * a + 2 * b + c + d → E' = a + b + 2 * d + e → F' = a + b + d + f →
    ((a, b, c, d, e, f) : Q) [fm]⊢* (0, 0, C', 0, E', F') := by
  intro M
  induction' M using Nat.strongRecOn with M IH
  intro a b c d e f C' E' F' hM hL hS hC hE hF
  by_cases h1 : 1 ≤ b ∧ 1 ≤ c
  · obtain ⟨hb, hc⟩ := h1
    rcases b with _ | b'; · omega
    rcases c with _ | c'; · omega
    step fm
    refine IH _ ?_ _ _ _ _ _ _ C' E' F' rfl ?_ ?_ ?_ ?_ ?_ <;> omega
  · by_cases ha : 1 ≤ a
    · rcases a with _ | a'; · omega
      by_cases hd : 1 ≤ d
      · rcases d with _ | d'; · omega
        rcases b with _ | b'
        · step fm
          refine IH _ ?_ _ _ _ _ _ _ C' E' F' rfl ?_ ?_ ?_ ?_ ?_ <;> omega
        · have hc0 : c = 0 := by by_contra hh; exact h1 ⟨by omega, by omega⟩
          subst hc0
          step fm
          refine IH _ ?_ _ _ _ _ _ _ C' E' F' rfl ?_ ?_ ?_ ?_ ?_ <;> omega
      · have hd0 : d = 0 := by omega
        subst hd0
        rcases b with _ | b'
        · step fm
          refine IH _ ?_ _ _ _ _ _ _ C' E' F' rfl ?_ ?_ ?_ ?_ ?_ <;> omega
        · have hc0 : c = 0 := by by_contra hh; exact h1 ⟨by omega, by omega⟩
          subst hc0
          step fm
          refine IH _ ?_ _ _ _ _ _ _ C' E' F' rfl ?_ ?_ ?_ ?_ ?_ <;> omega
    · have ha0 : a = 0 := by omega
      subst ha0
      have hc1 : 1 ≤ c := by omega
      have hb0 : b = 0 := by by_contra hh; exact h1 ⟨by omega, hc1⟩
      subst hb0
      have hd0 : d = 0 := by by_contra hh; exact hS ⟨rfl, rfl, by omega⟩
      subst hd0
      refine ⟨0, ?_⟩
      have hCc : C' = c := by omega
      have hEe : E' = e := by omega
      have hFf : F' = f := by omega
      subst hCc hEe hFf
      rfl

/-- Canonical doubling macro. -/
theorem macroStep (e g h : ℕ) : (Cf (e, g, h)) [fm]⊢⁺ (Cf (2 * e + 1, g + 1, h + e)) := by
  show ((0, 0, e + 1 + g, 0, e, h + 1) : Q) [fm]⊢⁺
    (0, 0, (2 * e + 1) + 1 + (g + 1), 0, 2 * e + 1, (h + e) + 1)
  have p1 : ((0, 0, e + 1 + g, 0, e, h + 1) : Q) [fm]⊢* (0, 0, e + 1 + g, e, 0, h + 1) := by
    have h := phase1 e (e + 1 + g) 0 (h + 1)
    rwa [Nat.zero_add] at h
  refine stepStar_stepPlus_stepPlus p1 ?_
  step fm
  exact drain (0 + 2 * 1 + 4 * e) 0 1 (e + 1 + g) e 0 h
    ((2 * e + 1) + 1 + (g + 1)) (2 * e + 1) ((h + e) + 1)
    rfl (by omega) (by omega) (by omega) (by omega) (by omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := Cf (1, 1, 0)) (by show c₀ [fm]⊢* _; execute fm 1)
  apply progress_nonhalt_simple Cf (1, 1, 0)
  intro i
  obtain ⟨e, g, h⟩ := i
  exact ⟨(2 * e + 1, g + 1, h + e), macroStep e g h⟩

end Sz23_694_unofficial_230
