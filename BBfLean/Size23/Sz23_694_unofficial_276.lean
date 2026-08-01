import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_155

/-!
# sz23_694_unofficial #276: [35/6, 1/20, 11/2, 28/5, 3/7, 5/11]

Vector representation:
```
-1 -1  1  1  0
-2  0 -1  0  0
-1  0  0  0  1
 2  0 -1  1  0
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid.

It is a register relabeling of #155: with `σ⟨a,b,c,d,e⟩ = ⟨c, a, b, d, e⟩`, the conjugacy
`fm155 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c155₀`, but `c₀` reaches
`⟨0, 0, 1, 0, 0⟩` in 2 steps and `σ⟨0, 0, 1, 0, 0⟩ = c155₀`, so a finite prefix is discarded
with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_155 : halts fm c₀ ↔ halts fm155 c155₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #155. Nothing is duplicated here.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_276

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+2, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Machine #155. -/
abbrev fm155 := Sz23_694_unofficial_155.fm

/-- The start configuration of #155. -/
abbrev c155₀ := Sz23_694_unofficial_155.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨c, a, b, d, e⟩`. -/
def σ : Q → Sz23_694_unofficial_155.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨c, a, b, d, e⟩

/-- **The conjugacy** `fm155 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm155 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- `c₀` reaches a configuration that `σ` sends exactly to `c155₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 0, 1, 0, 0⟩ : Q) := by execute fm 2

/-- **#276 halts iff #155 halts.** -/
theorem halts_iff_155 : halts fm c₀ ↔ halts fm155 c155₀ :=
  (Conj.halts_iff_of_stepStar shift).trans
    (Conj.halts_conj conj (⟨0, 0, 1, 0, 0⟩ : Q)).symm

end Sz23_694_unofficial_276
