import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_153

/-!
# sz23_694_unofficial #553: [77/15, 1/147, 99/7, 2/3, 5/11, 7/2]

Vector representation:
```
 0 -1 -1  1  1
 0 -1  0 -2  0
 0  2  0 -1  1
 1 -1  0  0  0
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program may be a Cryptid.

It is a register relabeling of #153: with `σ⟨a,b,c,d,e⟩ = ⟨d, b, c, e, a⟩`, the conjugacy
`fm153 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c153₀`, but `c₀` reaches
`⟨0, 0, 0, 1, 0⟩` in 1 step and `σ⟨0, 0, 0, 1, 0⟩ = c153₀`, so a finite prefix is discarded
with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_153 : halts fm c₀ ↔ halts fm153 c153₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #153. Nothing is duplicated here.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_553

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+2, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Machine #153. -/
abbrev fm153 := Sz23_694_unofficial_153.fm

/-- The start configuration of #153. -/
abbrev c153₀ := Sz23_694_unofficial_153.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨d, b, c, e, a⟩`. -/
def σ : Q → Sz23_694_unofficial_153.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨d, b, c, e, a⟩

/-- **The conjugacy** `fm153 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm153 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- `c₀` reaches a configuration that `σ` sends exactly to `c153₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 0, 0, 1, 0⟩ : Q) := by execute fm 1

/-- **#553 halts iff #153 halts.** -/
theorem halts_iff_153 : halts fm c₀ ↔ halts fm153 c153₀ :=
  (Conj.halts_iff_of_stepStar shift).trans
    (Conj.halts_conj conj (⟨0, 0, 0, 1, 0⟩ : Q)).symm

end Sz23_694_unofficial_553
