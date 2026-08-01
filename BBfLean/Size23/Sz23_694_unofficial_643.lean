import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_323

/-!
# sz23_694_unofficial #643: [9/35, 1/15, 8/5, 55/3, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
 0 -1 -1  0  0
 3  0 -1  0  0
 0 -1  1  0  1
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program may be a Cryptid.

It is a register-rotation of #323, and equals #642 on the nose: those two differ only by
swapping the priority of two rules with disjoint guards, `b ≥ 1 ∧ c = 0` versus
`b = 0 ∧ c ≥ 1`, so `fm642 = fm643` as total functions. With `σ⟨a,b,c,d,e⟩ = ⟨b,c,d,e,a⟩`
the conjugacy `fm323 ∘ σ = σ ∘ fm` holds as an identity of *total* functions (`conj`).
Here `σ c₀ ≠ c323₀`, but one opening step fixes that: `c₀ ⊢ ⟨0,1,0,0,0⟩` and
`σ⟨0,1,0,0,0⟩ = c323₀`, so a finite prefix is discarded with `Conj.halts_iff_of_stepStar`.

Hence `halts_iff_323 : halts fm c₀ ↔ halts fm323 c323₀`, and **all** of the analysis of
this machine lives in #323: the canonical family, the complete macro table, the
`⌊3S/2⌋+1` base-2 odometer, and the Collatz-like counter-positivity invariant that is
the reason it is a Cryptid. Nothing is duplicated here.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_643

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Machine #323. -/
abbrev fm323 := Sz23_694_unofficial_323.fm

/-- The start configuration of #323. -/
abbrev c323₀ := Sz23_694_unofficial_323.c₀

/-- The register relabeling: rotate `⟨a,b,c,d,e⟩ ↦ ⟨b,c,d,e,a⟩`. -/
def σ : Q → Sz23_694_unofficial_323.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨b, c, d, e, a⟩

/-- **The conjugacy** `fm323 ∘ σ = σ ∘ fm`, as an identity of total functions — so it
transports halting, not merely orbits. -/
theorem conj (q : Q) : fm323 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- One opening `R6` moves the token to register `b`; `σ` sends that configuration
exactly to `c323₀`. -/
theorem shift : c₀ [fm]⊢* (⟨0, 1, 0, 0, 0⟩ : Q) := by execute fm 1

/-- **#643 halts iff #323 halts.** -/
theorem halts_iff_323 : halts fm c₀ ↔ halts fm323 c323₀ :=
  (Conj.halts_iff_of_stepStar shift).trans (Conj.halts_conj conj (⟨0, 1, 0, 0, 0⟩ : Q)).symm

end Sz23_694_unofficial_643
