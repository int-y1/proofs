import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Cryptid

Summary of some Cryptids seen so far.
-/

def hydra_iterate
    (r_num r_den : ℤ) (geo_offset : List ℤ) (walk_offset : List ℤ)
    : ℤ × ℤ → ℤ × ℤ := fun init ↦ match init with
  | (x, y) => (
    r_num * (x / r_den) + geo_offset.getD (x % r_den).toNat 0,
    y + walk_offset.getD (x % r_den).toNat 0
  )

/-- `Hydra` defines Cryptids that use a geometric series and a random walk. -/
def Hydra
    (r_num r_den : ℕ) (geo_offset : List ℤ) (walk_offset : List ℤ) (init : ℤ × ℤ)
    : Prop :=
  ∀ n : ℕ, ((hydra_iterate r_num r_den geo_offset walk_offset)^[n] init).2 ≥ 0
