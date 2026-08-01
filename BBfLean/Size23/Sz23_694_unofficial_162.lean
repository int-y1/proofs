import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_160

/-!
# sz23_694_unofficial #162: [14/15, 1/6, 63/2, 121/3, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -1  0  0  0
-1  2  0  1  0
 0 -1  0  0  2
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It is a register relabeling of #160: with `σ⟨a,b,c,d,e⟩ = ⟨a, b, c, d, e⟩`, the conjugacy
`fm160 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Moreover `σ c₀ = c160₀`, so the two machines
have literally the same halting behaviour.

Hence `halts_iff_160 : halts fm c₀ ↔ halts fm160 c160₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #160. Nothing is duplicated here.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_162

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Machine #160. -/
abbrev fm160 := Sz23_694_unofficial_160.fm

/-- The start configuration of #160. -/
abbrev c160₀ := Sz23_694_unofficial_160.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨a, b, c, d, e⟩`. -/
def σ : Q → Sz23_694_unofficial_160.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩

/-- **The conjugacy** `fm160 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm160 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- **#162 halts iff #160 halts.** -/
theorem halts_iff_160 : halts fm c₀ ↔ halts fm160 c160₀ :=
  (Conj.halts_conj conj c₀).symm

end Sz23_694_unofficial_162
