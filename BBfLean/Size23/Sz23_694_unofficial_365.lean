import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_210

/-!
# sz23_694_unofficial #365: [5/6, 1/50, 7/2, 44/5, 9/11, 5/7]

Vector representation:
```
-1 -1  1  0  0
-1  0 -2  0  0
-1  0  0  1  0
 2  0 -1  0  1
 0  2  0  0 -1
 0  0  1 -1  0
```

This Fractran program may be a Cryptid.

It is a register relabeling of #210: with `σ⟨a,b,c,d,e⟩ = ⟨c, a, b, d, e⟩`, the conjugacy
`fm210 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c210₀`, but `c₀` reaches
`⟨0, 0, 1, 0, 0⟩` in 2 steps and `σ⟨0, 0, 1, 0, 0⟩ = c210₀`, so a finite prefix is discarded
with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_210 : halts fm c₀ ↔ halts fm210 c210₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #210. Nothing is duplicated here.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_365

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+2, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Machine #210. -/
abbrev fm210 := Sz23_694_unofficial_210.fm

/-- The start configuration of #210. -/
abbrev c210₀ := Sz23_694_unofficial_210.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨c, a, b, d, e⟩`. -/
def σ : Q → Sz23_694_unofficial_210.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨c, a, b, d, e⟩

/-- **The conjugacy** `fm210 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm210 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- `c₀` reaches a configuration that `σ` sends exactly to `c210₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 0, 1, 0, 0⟩ : Q) := by execute fm 2

/-- **#365 halts iff #210 halts.** -/
theorem halts_iff_210 : halts fm c₀ ↔ halts fm210 c210₀ :=
  (Conj.halts_iff_of_stepStar shift).trans
    (Conj.halts_conj conj (⟨0, 0, 1, 0, 0⟩ : Q)).symm

end Sz23_694_unofficial_365
