import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_273

/-!
# sz23_694_unofficial #274: [35/6, 1/10, 28/5, 121/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  1  0
-1  0 -1  0  0
 2  0 -1  1  0
-1  0  0  0  2
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid.

It is a register relabeling of #273: with `σ⟨a,b,c,d,e⟩ = ⟨a, b, c, d, e⟩`, the conjugacy
`fm273 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`), which is what makes
it transport halting rather than merely orbits. Moreover `σ c₀ = c273₀`, so the two machines
have literally the same halting behaviour.

Hence `halts_iff_273 : halts fm c₀ ↔ halts fm273 c273₀`, and **all** of the analysis of this
machine — the canonical family, the complete macro table, and the Collatz-like positivity
invariant that is the reason it is a Cryptid — lives in #273. Nothing is duplicated here.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_274

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Machine #273. -/
abbrev fm273 := Sz23_694_unofficial_273.fm

/-- The start configuration of #273. -/
abbrev c273₀ := Sz23_694_unofficial_273.c₀

/-- The register relabeling `⟨a,b,c,d,e⟩ ↦ ⟨a, b, c, d, e⟩`. -/
def σ : Q → Sz23_694_unofficial_273.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩

/-- **The conjugacy** `fm273 ∘ σ = σ ∘ fm`, as an identity of total functions. -/
theorem conj (q : Q) : fm273 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;>
    rcases b with _ | b <;>
    rcases c with _ | c <;>
    rcases d with _ | d <;>
    rcases e with _ | e <;>
    rfl

/-- **#274 halts iff #273 halts.** -/
theorem halts_iff_273 : halts fm c₀ ↔ halts fm273 c273₀ :=
  (Conj.halts_conj conj c₀).symm

end Sz23_694_unofficial_274
