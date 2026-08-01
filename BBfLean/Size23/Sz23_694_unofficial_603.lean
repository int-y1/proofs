import BBfLean.FM
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_602

/-!
# sz23_694_unofficial #603: [9/10, 1/6, 343/2, 22/3, 5/11, 3/7]

Vector representation:
```
-1  2 -1  0  0
-1 -1  0  0  0
-1  0  0  3  0
 1 -1  0  0  1
 0  0  1  0 -1
 0  1  0 -1  0
```

This Fractran program may be a Cryptid.

It is the `d ↔ e` mirror of #602. Writing `σ` for the involution swapping registers `d`
and `e`, the conjugacy `fm602 ∘ σ = σ ∘ fm` holds as an identity of *total* functions
(`conj`), and `σ c₀ = c602₀`. The two machines list their `a ≥ 1` rule and their
`b ≥ 1` rule in the opposite order, but those two rules have disjoint guards —
`a = 0 ∧ b ≥ 1` versus `a ≥ 1 ∧ b = 0` — so the priority flip is invisible and the
conjugacy is exact rather than merely orbit-wise.

Hence `halts_iff_602 : halts fm c₀ ↔ halts fm602 c602₀`, and **all** of the analysis of
this machine lives in #602: the canonical family, the complete macro table, the
`⌊3S/2⌋+1` base-2 odometer, and the Collatz-like counter-positivity invariant that is
the reason it is a Cryptid. Nothing is duplicated here.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_603

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Machine #602. -/
abbrev fm602 := Sz23_694_unofficial_602.fm

/-- The start configuration of #602. -/
abbrev c602₀ := Sz23_694_unofficial_602.c₀

/-- The register relabeling: swap `d` and `e`. -/
def σ : Q → Sz23_694_unofficial_602.Q := fun q ↦ match q with
  | ⟨a, b, c, d, e⟩ => ⟨a, b, c, e, d⟩

/-- **The conjugacy** `fm602 ∘ σ = σ ∘ fm`, as an identity of total functions — so it
transports halting, not merely orbits. -/
theorem conj (q : Q) : fm602 (σ q) = (fm q).map σ := by
  obtain ⟨a, b, c, d, e⟩ := q
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- **#603 halts iff #602 halts.** -/
theorem halts_iff_602 : halts fm c₀ ↔ halts fm602 c602₀ :=
  (Conj.halts_conj conj c₀).symm

end Sz23_694_unofficial_603
