import BBfLean.FM
import Mathlib.Logic.Function.Iterate

/-!
# Transporting halting along a conjugacy of Fractran machines

Many machines in a Size-`n` list are register relabelings of one another. If `σ`
intertwines two machines as an identity of **total** functions,

  `fm₂ (σ q) = (fm₁ q).map σ`   for every `q : Q₁`,

then `σ` transports halting exactly: `halts fm₂ (σ q) ↔ halts fm₁ q` (`Conj.halts_conj`).

The totality matters. An orbit-wise correspondence would not be enough, because halting
is precisely the statement that the orbit reaches a configuration where the step function
is `none` — so the correspondence has to hold at the dead configurations too. In practice
a register permutation `σ` gives this even when the two machines list their rules in
different orders, provided the rules whose priority is flipped have disjoint guards.

Also here: `Conj.halts_iff_of_stepStar`, which discards a finite prefix, for the common
case where the two start configurations correspond only after a few steps.
-/

namespace Conj

universe u v

variable {Q₁ : Type u} {Q₂ : Type v} {fm₁ : @FM Q₁} {fm₂ : @FM Q₂} {σ : Q₁ → Q₂}
  {c₁ c₂ : Q₁}

/-- Halting is invariant along a finite run. -/
theorem halts_iff_of_stepStar (h : c₁ [fm₁]⊢* c₂) : halts fm₁ c₁ ↔ halts fm₁ c₂ :=
  ⟨fun h₁ ↦ not_not.1 fun h₂ ↦ stepStar_not_halts_not_halts h h₂ h₁, stepStar_halts h⟩

theorem bind_conj (h : ∀ q, fm₂ (σ q) = (fm₁ q).map σ) (o : Option Q₁) :
    (o.map σ).bind fm₂ = (o.bind fm₁).map σ := by
  cases o with
  | none => rfl
  | some q => exact h q

theorem repeat_conj (h : ∀ q, fm₂ (σ q) = (fm₁ q).map σ) (n : ℕ) (o : Option Q₁) :
    n.repeat (fun x ↦ x.bind fm₂) (o.map σ) = (n.repeat (fun x ↦ x.bind fm₁) o).map σ := by
  induction n with
  | zero => rw [Nat.repeat, Nat.repeat]
  | succ n ih => rw [Nat.repeat, Nat.repeat, ih]; exact bind_conj h _

theorem stepNat_conj (h : ∀ q, fm₂ (σ q) = (fm₁ q).map σ) (n : ℕ) (q : Q₁) :
    stepNat fm₂ n (σ q) = (stepNat fm₁ n q).map σ :=
  repeat_conj h n (some q)

theorem halted_conj (h : ∀ q, fm₂ (σ q) = (fm₁ q).map σ) (q : Q₁) :
    halted fm₂ (σ q) ↔ halted fm₁ q := by
  unfold halted; rw [h q]; cases fm₁ q <;> simp

theorem haltsIn_conj (h : ∀ q, fm₂ (σ q) = (fm₁ q).map σ) (n : ℕ) (q : Q₁) :
    haltsIn fm₂ (σ q) n ↔ haltsIn fm₁ q n := by
  constructor
  · rintro ⟨c', hc', hh⟩
    rw [stepNat_conj h] at hc'
    cases hq : stepNat fm₁ n q with
    | none => rw [hq] at hc'; simp at hc'
    | some q' =>
      rw [hq] at hc'
      simp only [Option.map_some, Option.some.injEq] at hc'
      subst hc'
      exact ⟨q', hq, (halted_conj h q').1 hh⟩
  · rintro ⟨c', hc', hh⟩
    exact ⟨σ c', by rw [stepNat_conj h, hc']; rfl, (halted_conj h c').2 hh⟩

/-- **Transport of halting along a conjugacy.** -/
theorem halts_conj (h : ∀ q, fm₂ (σ q) = (fm₁ q).map σ) (q : Q₁) :
    halts fm₂ (σ q) ↔ halts fm₁ q :=
  exists_congr fun n ↦ haltsIn_conj h n q

/-!
## Shared drivers

When two machines are *not* register relabelings but their proven macro tables are the
same abstract map, they can still be compared: exhibit one abstract state space `A` with
a total successor `next` and a "dead" predicate `D`, embed it into both machines by `f`
and `g`, and check that a live driver step is a `⊢⁺` on both sides while a dead driver
state halts on both sides.  Then the two machines halt together
(`halts_iff_of_driver`) — the driver reaches a dead state, or it doesn't, and each case
transfers to both machines at once.

This needs no arithmetic invariant and no shared "the counter stays positive"
proposition: the driver's own `D` plays that role, and it is never analysed.
-/

section Driver

variable {A : Type w} {next : A → A} {D : A → Prop} {f : A → Q₁} {g : A → Q₂}

private theorem halts_of_driver (h : ∀ x, ¬ D x → (f x) [fm₁]⊢⁺ (f (next x)))
    (d : ∀ x, D x → halts fm₁ (f x)) :
    ∀ (k : ℕ) (x : A), D (next^[k] x) → halts fm₁ (f x) := by
  intro k
  induction k with
  | zero => exact fun x hx ↦ d x hx
  | succ k ih =>
    intro x hx
    by_cases hDx : D x
    · exact d x hDx
    · rw [Function.iterate_succ_apply] at hx
      exact stepPlus_halts (h x hDx) (ih (next x) hx)

private theorem nonhalt_of_driver (h : ∀ x, ¬ D x → (f x) [fm₁]⊢⁺ (f (next x)))
    (x : A) (hx : ∀ k, ¬ D (next^[k] x)) : ¬ halts fm₁ (f x) := by
  refine progress_nonhalt (fun q ↦ ∃ k, q = f (next^[k] x)) ?_ ⟨0, rfl⟩
  rintro q ⟨k, rfl⟩
  refine ⟨f (next^[k+1] x), ⟨k+1, rfl⟩, ?_⟩
  rw [Function.iterate_succ_apply']
  exact h _ (hx k)

/-- **Two machines driven by one abstract state space halt together.** -/
theorem halts_iff_of_driver
    (h₁ : ∀ x, ¬ D x → (f x) [fm₁]⊢⁺ (f (next x)))
    (h₂ : ∀ x, ¬ D x → (g x) [fm₂]⊢⁺ (g (next x)))
    (d₁ : ∀ x, D x → halts fm₁ (f x))
    (d₂ : ∀ x, D x → halts fm₂ (g x))
    (x : A) : halts fm₁ (f x) ↔ halts fm₂ (g x) := by
  by_cases hk : ∃ k, D (next^[k] x)
  · obtain ⟨k, hkD⟩ := hk
    exact iff_of_true (halts_of_driver h₁ d₁ k x hkD) (halts_of_driver h₂ d₂ k x hkD)
  · have hk' : ∀ k, ¬ D (next^[k] x) := fun k hkD ↦ hk ⟨k, hkD⟩
    exact iff_of_false (nonhalt_of_driver h₁ x hk') (nonhalt_of_driver h₂ x hk')

end Driver

/-- **A change of coordinates intertwining two dynamics intertwines their iterates.**

Two `Hydra` props are often the *same* odometer in shifted coordinates: `x ↦ α * x + β`
sends one `hydra_iterate` to another, cyclically permuting `geo_offset` and `walk_offset`,
so the two props are literally different while the underlying orbits coincide. Checking
`G ∘ Ψ = Ψ ∘ F` on each residue class and then applying this lemma transports the walk. -/
theorem semiconj_iterate {α : Type*} {F G : α → α} (Ψ : α → α)
    (h : ∀ p, G (Ψ p) = Ψ (F p)) : ∀ n p, G^[n] (Ψ p) = Ψ (F^[n] p) := by
  intro n
  induction n with
  | zero => intro p; rfl
  | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply, h, ih, ← Function.iterate_succ_apply]

end Conj
