import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_11

/-!
# sz23_694_unofficial #52: [1/24, 9/10, 14/3, 11/2, 5/7, 3/11]

Vector representation:
```
-3 -1  0  0  0
-1  2 -1  0  0
 1 -1  0  1  0
-1  0  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It is a register relabeling of #11: with `σ⟨a,b,c,d,e⟩ = ⟨e, a, b, c, d⟩`, the conjugacy
`fm11 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c11₀`, but `c₀` reaches
`⟨0, 0, 0, 0, 1⟩` in 1 step and `σ⟨0, 0, 0, 0, 1⟩ = c11₀`, so a finite prefix is discarded
with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_11 : halts fm c₀ ↔ halts fm11 c11₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #11. Nothing is duplicated here.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_52

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+3, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Machine #11. -/
abbrev fm11 := Sz23_694_unofficial_11.fm

/-- The start configuration of #11. -/
abbrev c11₀ := Sz23_694_unofficial_11.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨e, a, b, c, d⟩`. -/
def σ : Q → Sz23_694_unofficial_11.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨e, a, b, c, d⟩

/-- **The conjugacy** `fm11 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm11 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | _ | _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- `c₀` reaches a configuration that `σ` sends exactly to `c11₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 0, 0, 0, 1⟩ : Q) := by execute fm 1

/-- **#52 halts iff #11 halts.** -/
theorem halts_iff_11 : halts fm c₀ ↔ halts fm11 c11₀ :=
  (Conj.halts_iff_of_stepStar shift).trans
    (Conj.halts_conj conj (⟨0, 0, 0, 0, 1⟩ : Q)).symm

end Sz23_694_unofficial_52
