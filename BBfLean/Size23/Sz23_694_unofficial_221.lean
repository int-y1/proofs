import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_220

/-!
# sz23_694_unofficial #221: [2/15, 1/6, 63/2, 121/3, 25/7, 2/11]

Vector representation:
```
 1 -1 -1  0  0
-1 -1  0  0  0
-1  2  0  1  0
 0 -1  0  0  2
 0  0  2 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

It is a register relabeling of #220: with `σ⟨a,b,c,d,e⟩ = ⟨a, b, c, e, d⟩`, the conjugacy
`fm220 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Moreover `σ c₀ = c220₀`, so the two machines
have literally the same halting behaviour.

Hence `halts_iff_220 : halts fm c₀ ↔ halts fm220 c220₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #220. Nothing is duplicated here.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_221

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Machine #220. -/
abbrev fm220 := Sz23_694_unofficial_220.fm

/-- The start configuration of #220. -/
abbrev c220₀ := Sz23_694_unofficial_220.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨a, b, c, e, d⟩`. -/
def σ : Q → Sz23_694_unofficial_220.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨a, b, c, e, d⟩

/-- **The conjugacy** `fm220 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm220 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- **#221 halts iff #220 halts.** -/
theorem halts_iff_220 : halts fm c₀ ↔ halts fm220 c220₀ :=
  (Conj.halts_conj conj c₀).symm

end Sz23_694_unofficial_221
