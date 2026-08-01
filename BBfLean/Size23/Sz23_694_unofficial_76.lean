import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_11

/-!
# sz23_694_unofficial #76: [1/54, 4/15, 21/2, 11/3, 5/7, 2/11]

Vector representation:
```
-1 -3  0  0  0
 2 -1 -1  0  0
-1  1  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

It is a register relabeling of #11: with `σ⟨a,b,c,d,e⟩ = ⟨e, b, a, c, d⟩`, the conjugacy
`fm11 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Here `σ c₀ ≠ c11₀`; instead `σ c₀ =
⟨0, 0, 1, 0, 0⟩`, which #11 reaches from `c11₀` in 1 step, so the finite prefix is discarded
on the #11 side with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_11 : halts fm c₀ ↔ halts fm11 c11₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #11. Nothing is duplicated here.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_76

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+3, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Machine #11. -/
abbrev fm11 := Sz23_694_unofficial_11.fm

/-- The start configuration of #11. -/
abbrev c11₀ := Sz23_694_unofficial_11.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨e, b, a, c, d⟩`. -/
def σ : Q → Sz23_694_unofficial_11.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨e, b, a, c, d⟩

/-- **The conjugacy** `fm11 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm11 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | _ | _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- #11 reaches `σ c₀` from its own start configuration. -/
theorem shift : c11₀ [fm11]⊢* (⟨0, 0, 1, 0, 0⟩ : Sz23_694_unofficial_11.Q) := by execute fm11 1

/-- **#76 halts iff #11 halts.** -/
theorem halts_iff_11 : halts fm c₀ ↔ halts fm11 c11₀ :=
  (Conj.halts_conj conj c₀).symm.trans
    (Conj.halts_iff_of_stepStar shift).symm

end Sz23_694_unofficial_76
