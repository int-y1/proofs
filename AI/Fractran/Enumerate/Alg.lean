import AI.Fractran.Enumerate.Decider
import AI.Fractran.Enumerate.Canon
import AI.Fractran.Enumerate.CanonGen
import AI.Fractran.Bounded.Matrix
import Mathlib.Tactic

/-!
# Fractran busy beaver: slot-matrix transfer lemmas

`rowL1_rowOf`: the slot matrix of a program with injective prime slots
has total `L1` norm equal to `primesUsed` (used in
`Enumerate/Complete.lean`'s `exists_slot_matrix_of_attains`).
-/
namespace Fractran

/-- The `L1` norm of the slot row of a fraction is `Ω(num) + Ω(den)`:
at each slot prime at most one of numerator/denominator factorization is
nonzero (coprimality), and factorization sums over the slots recover `Ω`. -/
lemma rowL1_rowOf {p : ℕ} {slot : Fin (p + 1) → ℕ}
    (hslotinj : Function.Injective slot) (hslotprime : ∀ j, (slot j).Prime)
    {q : ℚ} (hqpos : 0 < q)
    (hsupp : ∀ prime, q.num.natAbs.factorization prime ≠ 0 ∨
      q.den.factorization prime ≠ 0 → ∃ j, slot j = prime) :
    rowL1 (rowOf slot q) =
      omega q.num.natAbs + omega q.den := by
  have hnumne : q.num.natAbs ≠ 0 :=
    (Int.natAbs_pos.mpr (Rat.num_pos.mpr hqpos).ne').ne'
  have hterm : ∀ j, ((rowOf slot q) j).natAbs =
      q.num.natAbs.factorization (slot j) + q.den.factorization (slot j) := by
    intro j
    have hcop : q.num.natAbs.factorization (slot j) = 0 ∨
        q.den.factorization (slot j) = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨hn, hd⟩ := hcon
      have hdvd1 : slot j ∣ q.num.natAbs :=
        prime_dvd_of_factorization_ne_zero hnumne hn
      have hdvd2 : slot j ∣ q.den :=
        prime_dvd_of_factorization_ne_zero q.den_pos.ne' hd
      have hgcd : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
      have h1dvd : slot j ∣ 1 := by
        rw [← hgcd]
        exact Nat.dvd_gcd hdvd1 hdvd2
      exact (hslotprime j).ne_one (Nat.dvd_one.mp h1dvd)
    unfold rowOf
    rcases hcop with h0 | h0 <;> simp [h0]
  have hsumslot : ∀ n : ℕ, (∀ prime, n.factorization prime ≠ 0 →
        ∃ j, slot j = prime) →
      (∑ j, n.factorization (slot j)) = omega n := by
    intro n hn
    have hsub : n.factorization.support ⊆ Finset.univ.image slot := by
      intro prime hprime
      rw [Finsupp.mem_support_iff] at hprime
      obtain ⟨j, hj⟩ := hn prime hprime
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    have himage : (∑ j, n.factorization (slot j)) =
        ∑ prime ∈ Finset.univ.image slot, n.factorization prime := by
      rw [Finset.sum_image (fun x _ y _ h => hslotinj h)]
    rw [himage]
    have hsum : (∑ prime ∈ Finset.univ.image slot, n.factorization prime) =
        ∑ prime ∈ n.factorization.support, n.factorization prime :=
      (Finset.sum_subset hsub (fun prime _ hnotmem =>
        Finsupp.notMem_support_iff.mp hnotmem)).symm
    rw [hsum]
    rfl
  rw [rowL1_eq_sum]
  have h1 : (∑ j, q.num.natAbs.factorization (slot j)) =
      omega q.num.natAbs :=
    hsumslot _ (fun prime h0 => hsupp prime (Or.inl h0))
  have h2 : (∑ j, q.den.factorization (slot j)) = omega q.den :=
    hsumslot _ (fun prime h0 => hsupp prime (Or.inr h0))
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, h1, h2]

end Fractran
