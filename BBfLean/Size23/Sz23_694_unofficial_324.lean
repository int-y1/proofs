import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_323

/-!
# sz23_694_unofficial #324: [4/15, 1/6, 343/3, 33/2, 5/11, 2/7]

Vector representation:
```
 2 -1 -1  0  0
-1 -1  0  0  0
 0 -1  0  3  0
-1  1  0  0  1
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid.

It is the `d ↔ e` mirror of #323. Writing `σ` for the involution swapping registers `d`
and `e`, the conjugacy `fm323 ∘ σ = σ ∘ fm` holds as an identity of *total* functions
(`conj`), and `σ c₀ = c323₀`. The two machines list their `a ≥ 1` rule and their
`b ≥ 1` rule in the opposite order, but those two rules have disjoint guards —
`a = 0 ∧ b ≥ 1` versus `a ≥ 1 ∧ b = 0` — so the priority flip is invisible and the
conjugacy is exact rather than merely orbit-wise.

Hence `halts_iff_323 : halts fm c₀ ↔ halts fm323 c323₀`, and **all** of the analysis of
this machine lives in #323: the canonical family, the complete macro table, the
`D ↦ ⌊3D/2⌋+1` base-2 odometer, and the Collatz-like counter-positivity invariant that
is the reason it is a Cryptid. Nothing is duplicated here.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_324

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Machine #323. -/
abbrev fm323 := Sz23_694_unofficial_323.fm

/-- The start configuration of #323 (the same tuple as `c₀`, at #323's type). -/
abbrev c323₀ := Sz23_694_unofficial_323.c₀

/-- The register relabeling: swap `d` and `e`. -/
def σ : Q → Sz23_694_unofficial_323.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨a, b, c, e, d⟩

/-- **The conjugacy** `fm323 ∘ σ = σ ∘ fm`, as an identity of total functions — so it
transports halting, not merely orbits. -/
theorem conj (q : Q) : fm323 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- **#324 halts iff #323 halts.**  The `d ↔ e` relabeling is an exact conjugacy of
total step functions and fixes the start configuration, so the two machines have
literally the same halting behaviour. -/
theorem halts_iff_323 : halts fm c₀ ↔ halts fm323 c323₀ := (Conj.halts_conj conj c₀).symm

end Sz23_694_unofficial_324
