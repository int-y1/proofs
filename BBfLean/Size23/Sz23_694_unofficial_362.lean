import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_359

/-!
# sz23_694_unofficial #362: [5/6, 1/10, 49/2, 484/5, 3/11, 5/7]

Vector representation:
```
-1 -1  1  0  0
-1  0 -1  0  0
-1  0  0  2  0
 2  0 -1  0  2
 0  1  0  0 -1
 0  0  1 -1  0
```

This Fractran program may be a Cryptid.

It is a register relabeling of #359: with `σ⟨a,b,c,d,e⟩ = ⟨a, b, c, e, d⟩`, the conjugacy
`fm359 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Moreover `σ c₀ = c359₀`, so the two machines
have literally the same halting behaviour.

Hence `halts_iff_359 : halts fm c₀ ↔ halts fm359 c359₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #359. Nothing is duplicated here.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_362

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Machine #359. -/
abbrev fm359 := Sz23_694_unofficial_359.fm

/-- The start configuration of #359. -/
abbrev c359₀ := Sz23_694_unofficial_359.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨a, b, c, e, d⟩`. -/
def σ : Q → Sz23_694_unofficial_359.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨a, b, c, e, d⟩

/-- **The conjugacy** `fm359 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm359 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- **#362 halts iff #359 halts.** -/
theorem halts_iff_359 : halts fm c₀ ↔ halts fm359 c359₀ :=
  (Conj.halts_conj conj c₀).symm

end Sz23_694_unofficial_362
