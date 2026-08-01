import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_360

/-!
# sz23_694_unofficial #361: [5/6, 1/10, 49/2, 44/5, 9/11, 5/7]

Vector representation:
```
-1 -1  1  0  0
-1  0 -1  0  0
-1  0  0  2  0
 2  0 -1  0  1
 0  2  0  0 -1
 0  0  1 -1  0
```

This Fractran program may be a Cryptid.

It is a register relabeling of #360: with `σ⟨a,b,c,d,e⟩ = ⟨a, b, c, e, d⟩`, the conjugacy
`fm360 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Moreover `σ c₀ = c360₀`, so the two machines
have literally the same halting behaviour.

Hence `halts_iff_360 : halts fm c₀ ↔ halts fm360 c360₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #360. Nothing is duplicated here.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_361

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Machine #360. -/
abbrev fm360 := Sz23_694_unofficial_360.fm

/-- The start configuration of #360. -/
abbrev c360₀ := Sz23_694_unofficial_360.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨a, b, c, e, d⟩`. -/
def σ : Q → Sz23_694_unofficial_360.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨a, b, c, e, d⟩

/-- **The conjugacy** `fm360 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm360 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- **#361 halts iff #360 halts.** -/
theorem halts_iff_360 : halts fm c₀ ↔ halts fm360 c360₀ :=
  (Conj.halts_conj conj c₀).symm

end Sz23_694_unofficial_361
