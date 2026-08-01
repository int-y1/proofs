import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_304

/-!
# sz23_694_unofficial #651: [9/35, 1/45, 55/3, 4/5, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
 0 -2 -1  0  0
 0 -1  1  0  1
 2  0 -1  0  0
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program may be a Cryptid.

It is a register relabeling of #304: with `σ⟨a,b,c,d,e⟩ = ⟨b, c, d, e, a⟩`, the conjugacy
`fm304 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c304₀`, but `c₀` reaches
`⟨0, 1, 0, 0, 0⟩` in 1 step and `σ⟨0, 1, 0, 0, 0⟩ = c304₀`, so a finite prefix is discarded
with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_304 : halts fm c₀ ↔ halts fm304 c304₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #304. Nothing is duplicated here.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_651

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Machine #304. -/
abbrev fm304 := Sz23_694_unofficial_304.fm

/-- The start configuration of #304. -/
abbrev c304₀ := Sz23_694_unofficial_304.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨b, c, d, e, a⟩`. -/
def σ : Q → Sz23_694_unofficial_304.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨b, c, d, e, a⟩

/-- **The conjugacy** `fm304 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm304 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- `c₀` reaches a configuration that `σ` sends exactly to `c304₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 1, 0, 0, 0⟩ : Q) := by execute fm 1

/-- **#651 halts iff #304 halts.** -/
theorem halts_iff_304 : halts fm c₀ ↔ halts fm304 c304₀ :=
  (Conj.halts_iff_of_stepStar shift).trans
    (Conj.halts_conj conj (⟨0, 1, 0, 0, 0⟩ : Q)).symm

end Sz23_694_unofficial_651
