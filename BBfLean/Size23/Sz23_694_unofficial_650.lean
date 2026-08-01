import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_305

/-!
# sz23_694_unofficial #650: [9/35, 1/45, 4/5, 55/3, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
 0 -2 -1  0  0
 2  0 -1  0  0
 0 -1  1  0  1
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program may be a Cryptid.

It is a register relabeling of #305: with `σ⟨a,b,c,d,e⟩ = ⟨b, c, d, a, e⟩`, the conjugacy
`fm305 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c305₀`, but `c₀` reaches
`⟨0, 1, 0, 0, 0⟩` in 1 step and `σ⟨0, 1, 0, 0, 0⟩ = c305₀`, so a finite prefix is discarded
with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_305 : halts fm c₀ ↔ halts fm305 c305₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #305. Nothing is duplicated here.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_650

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Machine #305. -/
abbrev fm305 := Sz23_694_unofficial_305.fm

/-- The start configuration of #305. -/
abbrev c305₀ := Sz23_694_unofficial_305.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨b, c, d, a, e⟩`. -/
def σ : Q → Sz23_694_unofficial_305.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨b, c, d, a, e⟩

/-- **The conjugacy** `fm305 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm305 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- `c₀` reaches a configuration that `σ` sends exactly to `c305₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 1, 0, 0, 0⟩ : Q) := by execute fm 1

/-- **#650 halts iff #305 halts.** -/
theorem halts_iff_305 : halts fm c₀ ↔ halts fm305 c305₀ :=
  (Conj.halts_iff_of_stepStar shift).trans
    (Conj.halts_conj conj (⟨0, 1, 0, 0, 0⟩ : Q)).symm

end Sz23_694_unofficial_650
