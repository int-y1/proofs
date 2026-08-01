import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_47

/-!
# sz23_694_unofficial #72: [1/45, 25/21, 33/5, 4/3, 7/11, 5/2]

Vector representation:
```
 0 -2 -1  0  0
 0 -1  2 -1  0
 0  1 -1  0  1
 2 -1  0  0  0
 0  0  0  1 -1
-1  0  1  0  0
```

This Fractran program may be a Cryptid.

It is a register relabeling of #47: with `σ⟨a,b,c,d,e⟩ = ⟨c, b, d, e, a⟩`, the conjugacy
`fm47 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c47₀`, but `c₀` reaches
`⟨0, 0, 1, 0, 0⟩` in 1 step and `σ⟨0, 0, 1, 0, 0⟩ = c47₀`, so a finite prefix is discarded
with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_47 : halts fm c₀ ↔ halts fm47 c47₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #47. Nothing is duplicated here.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_72

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Machine #47. -/
abbrev fm47 := Sz23_694_unofficial_47.fm

/-- The start configuration of #47. -/
abbrev c47₀ := Sz23_694_unofficial_47.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨c, b, d, e, a⟩`. -/
def σ : Q → Sz23_694_unofficial_47.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨c, b, d, e, a⟩

/-- **The conjugacy** `fm47 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm47 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- `c₀` reaches a configuration that `σ` sends exactly to `c47₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 0, 1, 0, 0⟩ : Q) := by execute fm 1

/-- **#72 halts iff #47 halts.** -/
theorem halts_iff_47 : halts fm c₀ ↔ halts fm47 c47₀ :=
  (Conj.halts_iff_of_stepStar shift).trans
    (Conj.halts_conj conj (⟨0, 0, 1, 0, 0⟩ : Q)).symm

end Sz23_694_unofficial_72
