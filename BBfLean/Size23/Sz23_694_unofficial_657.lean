import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_317

/-!
# sz23_694_unofficial #657: [9/35, 1/75, 275/3, 2/5, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
 0 -1 -2  0  0
 0 -1  2  0  1
 1  0 -1  0  0
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program may be a Cryptid.

It is a register relabeling of #317: with `σ⟨a,b,c,d,e⟩ = ⟨b, c, d, e, a⟩`, the conjugacy
`fm317 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c317₀`, but `c₀` reaches
`⟨0, 1, 0, 0, 0⟩` in 1 step and `σ⟨0, 1, 0, 0, 0⟩ = c317₀`, so a finite prefix is discarded
with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_317 : halts fm c₀ ↔ halts fm317 c317₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #317. Nothing is duplicated here.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_657

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+2, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Machine #317. -/
abbrev fm317 := Sz23_694_unofficial_317.fm

/-- The start configuration of #317. -/
abbrev c317₀ := Sz23_694_unofficial_317.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨b, c, d, e, a⟩`. -/
def σ : Q → Sz23_694_unofficial_317.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨b, c, d, e, a⟩

/-- **The conjugacy** `fm317 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm317 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- `c₀` reaches a configuration that `σ` sends exactly to `c317₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 1, 0, 0, 0⟩ : Q) := by execute fm 1

/-- **#657 halts iff #317 halts.** -/
theorem halts_iff_317 : halts fm c₀ ↔ halts fm317 c317₀ :=
  (Conj.halts_iff_of_stepStar shift).trans
    (Conj.halts_conj conj (⟨0, 1, 0, 0, 0⟩ : Q)).symm

end Sz23_694_unofficial_657
