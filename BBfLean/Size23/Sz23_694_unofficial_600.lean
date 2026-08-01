import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_321

/-!
# sz23_694_unofficial #600: [9/10, 1/24, 14/3, 11/2, 5/7, 3/11]

Vector representation:
```
-1  2 -1  0  0
-3 -1  0  0  0
 1 -1  0  1  0
-1  0  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It is a register relabeling of #321: with `σ⟨a,b,c,d,e⟩ = ⟨b, a, c, d, e⟩`, the conjugacy
`fm321 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c321₀`, but `c₀` reaches
`⟨0, 1, 0, 0, 0⟩` in 2 steps and `σ⟨0, 1, 0, 0, 0⟩ = c321₀`, so a finite prefix is discarded
with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_321 : halts fm c₀ ↔ halts fm321 c321₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #321. Nothing is duplicated here.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_600

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+3, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Machine #321. -/
abbrev fm321 := Sz23_694_unofficial_321.fm

/-- The start configuration of #321. -/
abbrev c321₀ := Sz23_694_unofficial_321.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨b, a, c, d, e⟩`. -/
def σ : Q → Sz23_694_unofficial_321.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨b, a, c, d, e⟩

/-- **The conjugacy** `fm321 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm321 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | _ | _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- `c₀` reaches a configuration that `σ` sends exactly to `c321₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 1, 0, 0, 0⟩ : Q) := by execute fm 2

/-- **#600 halts iff #321 halts.** -/
theorem halts_iff_321 : halts fm c₀ ↔ halts fm321 c321₀ :=
  (Conj.halts_iff_of_stepStar shift).trans
    (Conj.halts_conj conj (⟨0, 1, 0, 0, 0⟩ : Q)).symm

end Sz23_694_unofficial_600
