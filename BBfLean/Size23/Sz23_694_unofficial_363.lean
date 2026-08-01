import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_207

/-!
# sz23_694_unofficial #363: [5/6, 1/50, 196/5, 11/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  0  0
-1  0 -2  0  0
 2  0 -1  2  0
-1  0  0  0  1
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid.

It is a register relabeling of #207: with `σ⟨a,b,c,d,e⟩ = ⟨c, a, b, d, e⟩`, the conjugacy
`fm207 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c207₀`, but `c₀` reaches
`⟨0, 0, 1, 0, 0⟩` in 2 steps and `σ⟨0, 0, 1, 0, 0⟩ = c207₀`, so a finite prefix is discarded
with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_207 : halts fm c₀ ↔ halts fm207 c207₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #207. Nothing is duplicated here.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_363

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+2, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Machine #207. -/
abbrev fm207 := Sz23_694_unofficial_207.fm

/-- The start configuration of #207. -/
abbrev c207₀ := Sz23_694_unofficial_207.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨c, a, b, d, e⟩`. -/
def σ : Q → Sz23_694_unofficial_207.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨c, a, b, d, e⟩

/-- **The conjugacy** `fm207 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm207 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- `c₀` reaches a configuration that `σ` sends exactly to `c207₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 0, 1, 0, 0⟩ : Q) := by execute fm 2

/-- **#363 halts iff #207 halts.** -/
theorem halts_iff_207 : halts fm c₀ ↔ halts fm207 c207₀ :=
  (Conj.halts_iff_of_stepStar shift).trans
    (Conj.halts_conj conj (⟨0, 0, 1, 0, 0⟩ : Q)).symm

end Sz23_694_unofficial_363
