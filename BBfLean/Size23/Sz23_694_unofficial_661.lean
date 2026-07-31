import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #661: [9/35, 10/33, 1331/5, 49/2, 25/7]

Vector representation:
```
 0  2 -1 -1  0
 1 -1  1  0 -1
 0  0 -1  0  3
-1  0  0  2  0
 0  0  2 -1  0
```

This Fractran program doesn't halt.

This machine is the register-relabel `σ : (a,b,c,d,e) ↦ (a,b,d,e,c)` of the proven
machine #190, but with the priority of the two "growth" rules swapped, so the internal
step paths differ and the phase lemmas are re-derived natively here. The orbit passes
through canonical states `(a,0,0,0,e)` (registers `a` and `e` nonzero). From such a
state register `a` drains into `d` via R4, a short `R5 R1 R1` seed starts an `(R2 R1)`
loop that trades `d` and `e` for `a` and `b`, and a `R2/R3` tail refills `e`. The map
has two regimes: a clean escalator when `e ≥ 2a-3` (`d` runs out first) and a longer
regime when `e < 2a-3` (`e` runs out first, forcing a second `a`-drain and an `R5 R1 R1`
chain). After a finite bootstrap
`(1,0,0,0,0)→(2,0,0,0,7)→(6,0,0,0,16)→(22,0,0,0,33)→(135,0,0,0,273)→(538,0,0,0,548)→(2712,0,0,0,5430)`
the orbit settles into a two-macro cycle between the families `D6(a)=(a,0,0,0,2a+6)` and
`E13(a)=(a,0,0,0,a+13)`; every regime-2 state stays off the single halting residue, so
the machine runs forever. The proof establishes the two family macros plus the bootstrap
and closes with `progress_nonhalt`.

Author: Claude (Opus 4.8)
Tokens used: 173777
-/

namespace Sz23_694_unofficial_661

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+3⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | _ => none

/-! ## Single-step helper lemmas -/

theorem hR1 (A B C D E : ℕ) : ((A, B, C + 1, D + 1, E) : Q) [fm]⊢ (A, B + 2, C, D, E) := rfl
theorem hR5e (B D : ℕ) : ((0, B, 0, D + 1, 0) : Q) [fm]⊢ (0, B, 2, D, 0) := rfl
theorem hR1e (B C D : ℕ) : ((0, B, C + 1, D + 1, 0) : Q) [fm]⊢ (0, B + 2, C, D, 0) := rfl

/-! ## Phase lemmas -/

/-- Drain register `a` into `d` via R4 (needs `b = 0`, `c = 0`). -/
theorem r4drainA : ∀ A D E, ((A, 0, 0, D, E) : Q) [fm]⊢* (0, 0, 0, D + 2 * A, E) := by
  intro A
  induction A with
  | zero => intro D E; rw [show D + 2 * 0 = D from by ring]; finish
  | succ A ih =>
    intro D E
    step fm
    rw [show D + 2 * (A + 1) = (D + 2) + 2 * A from by ring]
    exact ih (D + 2) E

/-- Drain register `a` into `d` via R4 (needs `c = 0`, `e = 0`; `b` untouched). -/
theorem r4drainB : ∀ A B D, ((A, B, 0, D, 0) : Q) [fm]⊢* (0, B, 0, D + 2 * A, 0) := by
  intro A
  induction A with
  | zero => intro B D; rw [show D + 2 * 0 = D from by ring]; finish
  | succ A ih =>
    intro B D
    step fm
    rw [show D + 2 * (A + 1) = (D + 2) + 2 * A from by ring]
    exact ih B (D + 2)

/-- Seed: `R5 R1 R1` starts the growth loop (needs `a = b = c = 0`, `d ≥ 3`). -/
theorem seedL (D E : ℕ) : ((0, 0, 0, D + 3, E) : Q) [fm]⊢* (0, 4, 0, D, E) := by
  step fm; step fm; step fm; finish

/-- The `(R2 R1)` growth loop: each pair does `a+=1, b+=1, d-=1, e-=1` (needs `c = 0`,
`b ≥ 1`). -/
theorem loopC : ∀ K A B D E,
    ((A, B + 1, 0, D + K, E + K) : Q) [fm]⊢* (A + K, B + 1 + K, 0, D, E) := by
  intro K
  induction K with
  | zero =>
    intro A B D E
    rw [show D + 0 = D from by ring, show E + 0 = E from by ring,
      show A + 0 = A from by ring, show B + 1 + 0 = B + 1 from by ring]
    finish
  | succ K ih =>
    intro A B D E
    rw [show D + (K + 1) = (D + K) + 1 from by ring,
      show E + (K + 1) = (E + K) + 1 from by ring]
    step fm; step fm
    rw [show A + (K + 1) = (A + 1) + K from by ring,
      show B + 1 + (K + 1) = (B + 1) + 1 + K from by ring]
    exact ih (A + 1) (B + 1) D E

/-- The `R5 R1 R1` chain (with `a = c = e = 0`): each round does `b+=4, d-=3`. -/
theorem r5r1r1 : ∀ K B D, ((0, B, 0, D + 3 * K, 0) : Q) [fm]⊢* (0, B + 4 * K, 0, D, 0) := by
  intro K
  induction K with
  | zero =>
    intro B D
    rw [show D + 3 * 0 = D from by ring, show B + 4 * 0 = B from by ring]
    finish
  | succ K ih =>
    intro B D
    rw [show D + 3 * (K + 1) = ((D + 3 * K) + 2) + 1 from by ring]
    step fm; step fm; step fm
    rw [show B + 4 * (K + 1) = (B + 4) + 4 * K from by ring]
    exact ih (B + 4) D

/-- Tail drain: `R2`/`R3` interleave (with `d = 0`), preserving `a + b` into `a` and
refilling `e`, terminating at `b = c = 0`. Strong induction on `3b + c`. -/
theorem tailD : ∀ n A B C E, 3 * B + C = n → (B = 0 ∨ 1 ≤ C ∨ 1 ≤ E) →
    ((A, B, C, 0, E) : Q) [fm]⊢* (A + B, 0, 0, 0, 2 * B + E + 3 * C) := by
  intro n
  induction' n using Nat.strongRecOn with n ih
  intro A B C E hn hcond
  rcases B with _ | B
  · -- B = 0
    rcases C with _ | C
    · -- C = 0 : base case
      rw [show A + 0 = A from by ring, show 2 * 0 + E + 3 * 0 = E from by ring]
      finish
    · -- C + 1 : R3
      subst hn
      step fm
      have key := ih (3 * 0 + C) (by omega) A 0 C (E + 3) rfl (Or.inl rfl)
      rw [show 2 * 0 + E + 3 * (C + 1) = 2 * 0 + (E + 3) + 3 * C from by ring]
      exact key
  · -- B + 1
    rcases E with _ | E
    · -- E = 0
      rcases C with _ | C
      · -- B+1, 0, 0 : contradiction
        exfalso; rcases hcond with h | h | h <;> omega
      · -- B+1, C+1, 0 : R3
        subst hn
        step fm
        have key := ih (3 * (B + 1) + C) (by omega) A (B + 1) C 3 rfl (Or.inr (Or.inr (by omega)))
        rw [show 2 * (B + 1) + 0 + 3 * (C + 1) = 2 * (B + 1) + 3 + 3 * C from by ring]
        exact key
    · -- B+1, C, E+1 : R2
      subst hn
      step fm
      have key := ih (3 * B + (C + 1)) (by omega) (A + 1) B (C + 1) E rfl (Or.inr (Or.inl (by omega)))
      rw [show A + (B + 1) = (A + 1) + B from by ring,
        show 2 * (B + 1) + (E + 1) + 3 * C = 2 * B + E + 3 * (C + 1) from by ring]
      exact key

/-! ## Macros -/

theorem macro_D6 (m : ℕ) :
    ((2712 + m, 0, 0, 0, 5430 + 2 * m) : Q) [fm]⊢* (10846 + 4 * m, 0, 0, 0, 10859 + 4 * m) := by
  -- Ph1: R4-drain a into d
  apply stepStar_trans (c₂ := ((0, 0, 0, 5424 + 2 * m, 5430 + 2 * m) : Q))
  · have h := r4drainA (2712 + m) 0 (5430 + 2 * m)
    rw [show (0 : ℕ) + 2 * (2712 + m) = 5424 + 2 * m from by ring] at h
    exact h
  -- Ph2: seed
  apply stepStar_trans (c₂ := ((0, 4, 0, 5421 + 2 * m, 5430 + 2 * m) : Q))
  · have h := seedL (5421 + 2 * m) (5430 + 2 * m)
    rw [show (5421 + 2 * m) + 3 = 5424 + 2 * m from by ring] at h
    exact h
  -- Ph3: loop (K = 5421 + 2m), d runs out
  apply stepStar_trans (c₂ := ((5421 + 2 * m, 5425 + 2 * m, 0, 0, 9) : Q))
  · have h := loopC (5421 + 2 * m) 0 3 0 9
    rw [show (0 : ℕ) + (5421 + 2 * m) = 5421 + 2 * m from by ring,
      show (9 : ℕ) + (5421 + 2 * m) = 5430 + 2 * m from by ring,
      show (3 : ℕ) + 1 + (5421 + 2 * m) = 5425 + 2 * m from by ring,
      show (3 : ℕ) + 1 = 4 from by ring] at h
    exact h
  -- Tail
  have h := tailD (3 * (5425 + 2 * m) + 0) (5421 + 2 * m) (5425 + 2 * m) 0 9 rfl
    (Or.inr (Or.inr (by omega)))
  rw [show (5421 + 2 * m) + (5425 + 2 * m) = 10846 + 4 * m from by ring,
    show 2 * (5425 + 2 * m) + 9 + 3 * 0 = 10859 + 4 * m from by ring] at h
  exact h

theorem macro_E13 (j : ℕ) :
    ((10846 + 2 * j, 0, 0, 0, 10859 + 2 * j) : Q) [fm]⊢*
      (54259 + 10 * j, 0, 0, 0, 108524 + 20 * j) := by
  -- Ph1: R4-drain a into d
  apply stepStar_trans (c₂ := ((0, 0, 0, 21692 + 4 * j, 10859 + 2 * j) : Q))
  · have h := r4drainA (10846 + 2 * j) 0 (10859 + 2 * j)
    rw [show (0 : ℕ) + 2 * (10846 + 2 * j) = 21692 + 4 * j from by ring] at h
    exact h
  -- Ph2: seed
  apply stepStar_trans (c₂ := ((0, 4, 0, 21689 + 4 * j, 10859 + 2 * j) : Q))
  · have h := seedL (21689 + 4 * j) (10859 + 2 * j)
    rw [show (21689 + 4 * j) + 3 = 21692 + 4 * j from by ring] at h
    exact h
  -- Ph3: loop (K = 10859 + 2j), e runs out
  apply stepStar_trans (c₂ := ((10859 + 2 * j, 10863 + 2 * j, 0, 10830 + 2 * j, 0) : Q))
  · have h := loopC (10859 + 2 * j) 0 3 (10830 + 2 * j) 0
    rw [show (10830 + 2 * j) + (10859 + 2 * j) = 21689 + 4 * j from by ring,
      show (0 : ℕ) + (10859 + 2 * j) = 10859 + 2 * j from by ring,
      show (3 : ℕ) + 1 + (10859 + 2 * j) = 10863 + 2 * j from by ring,
      show (3 : ℕ) + 1 = 4 from by ring] at h
    exact h
  -- Ph4: R4-drain a into d (c = 0, e = 0)
  apply stepStar_trans (c₂ := ((0, 10863 + 2 * j, 0, 32548 + 6 * j, 0) : Q))
  · have h := r4drainB (10859 + 2 * j) (10863 + 2 * j) (10830 + 2 * j)
    rw [show (10830 + 2 * j) + 2 * (10859 + 2 * j) = 32548 + 6 * j from by ring] at h
    exact h
  -- Ph5: R5 R1 R1 chain (K = 10849 + 2j), leaving d = 1
  apply stepStar_trans (c₂ := ((0, 54259 + 10 * j, 0, 1, 0) : Q))
  · have h := r5r1r1 (10849 + 2 * j) (10863 + 2 * j) 1
    rw [show (1 : ℕ) + 3 * (10849 + 2 * j) = 32548 + 6 * j from by ring,
      show (10863 + 2 * j) + 4 * (10849 + 2 * j) = 54259 + 10 * j from by ring] at h
    exact h
  -- Ph6: final R5
  apply stepStar_trans (c₂ := ((0, 54259 + 10 * j, 2, 0, 0) : Q))
  · exact step_stepStar (hR5e (54259 + 10 * j) 0)
  -- Tail
  have h := tailD (3 * (54259 + 10 * j) + 2) 0 (54259 + 10 * j) 2 0 rfl
    (Or.inr (Or.inl (by omega)))
  rw [show (0 : ℕ) + (54259 + 10 * j) = 54259 + 10 * j from by ring,
    show 2 * (54259 + 10 * j) + 0 + 3 * 2 = 108524 + 20 * j from by ring] at h
  exact h

/-! ## Bootstrap -/

theorem boot1 : ((1, 0, 0, 0, 0) : Q) [fm]⊢* (2, 0, 0, 0, 7) := by execute fm 8
theorem boot2 : ((2, 0, 0, 0, 7) : Q) [fm]⊢* (6, 0, 0, 0, 16) := by execute fm 17
theorem boot3 : ((6, 0, 0, 0, 16) : Q) [fm]⊢* (22, 0, 0, 0, 33) := by execute fm 53

theorem boot4 : ((22, 0, 0, 0, 33) : Q) [fm]⊢* (135, 0, 0, 0, 273) := by
  apply stepStar_trans (c₂ := ((0, 0, 0, 44, 33) : Q)); · exact r4drainA 22 0 33
  apply stepStar_trans (c₂ := ((0, 4, 0, 41, 33) : Q)); · exact seedL 41 33
  apply stepStar_trans (c₂ := ((33, 37, 0, 8, 0) : Q)); · exact loopC 33 0 3 8 0
  apply stepStar_trans (c₂ := ((0, 37, 0, 74, 0) : Q)); · exact r4drainB 33 37 8
  apply stepStar_trans (c₂ := ((0, 133, 0, 2, 0) : Q)); · exact r5r1r1 24 37 2
  apply stepStar_trans (c₂ := ((0, 133, 2, 1, 0) : Q)); · exact step_stepStar (hR5e 133 1)
  apply stepStar_trans (c₂ := ((0, 135, 1, 0, 0) : Q)); · exact step_stepStar (hR1e 133 1 0)
  exact tailD (3 * 135 + 1) 0 135 1 0 rfl (Or.inr (Or.inl (by omega)))

theorem boot5 : ((135, 0, 0, 0, 273) : Q) [fm]⊢* (538, 0, 0, 0, 548) := by
  apply stepStar_trans (c₂ := ((0, 0, 0, 270, 273) : Q)); · exact r4drainA 135 0 273
  apply stepStar_trans (c₂ := ((0, 4, 0, 267, 273) : Q)); · exact seedL 267 273
  apply stepStar_trans (c₂ := ((267, 271, 0, 0, 6) : Q)); · exact loopC 267 0 3 0 6
  exact tailD (3 * 271 + 0) 267 271 0 6 rfl (Or.inr (Or.inr (by omega)))

theorem boot6 : ((538, 0, 0, 0, 548) : Q) [fm]⊢* (2712, 0, 0, 0, 5430) := by
  apply stepStar_trans (c₂ := ((0, 0, 0, 1076, 548) : Q)); · exact r4drainA 538 0 548
  apply stepStar_trans (c₂ := ((0, 4, 0, 1073, 548) : Q)); · exact seedL 1073 548
  apply stepStar_trans (c₂ := ((548, 552, 0, 525, 0) : Q)); · exact loopC 548 0 3 525 0
  apply stepStar_trans (c₂ := ((0, 552, 0, 1621, 0) : Q)); · exact r4drainB 548 552 525
  apply stepStar_trans (c₂ := ((0, 2712, 0, 1, 0) : Q)); · exact r5r1r1 540 552 1
  apply stepStar_trans (c₂ := ((0, 2712, 2, 0, 0) : Q)); · exact step_stepStar (hR5e 2712 0)
  exact tailD (3 * 2712 + 2) 0 2712 2 0 rfl (Or.inr (Or.inl (by omega)))

/-- The closed non-halting invariant: the finite bootstrap prefix together with the
two steady families `D6` and `E13`. -/
def P (q : Q) : Prop :=
  q = (1, 0, 0, 0, 0) ∨ q = (2, 0, 0, 0, 7) ∨ q = (6, 0, 0, 0, 16) ∨
  q = (22, 0, 0, 0, 33) ∨ q = (135, 0, 0, 0, 273) ∨ q = (538, 0, 0, 0, 548) ∨
  (∃ m, q = (2712 + m, 0, 0, 0, 5430 + 2 * m)) ∨
  (∃ j, q = (10846 + 2 * j, 0, 0, 0, 10859 + 2 * j))

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt P
  · intro c hc
    rcases hc with h | h | h | h | h | h | ⟨m, h⟩ | ⟨j, h⟩ <;> subst h
    · exact ⟨_, Or.inr (Or.inl rfl), stepStar_stepPlus boot1 (by decide)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), stepStar_stepPlus boot2 (by decide)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), stepStar_stepPlus boot3 (by decide)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        stepStar_stepPlus boot4 (by decide)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        stepStar_stepPlus boot5 (by decide)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide⟩)))))),
        stepStar_stepPlus boot6 (by decide)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨2 * m, by
        simp only [Prod.mk.injEq, true_and]; omega⟩)))))),
        stepStar_stepPlus (macro_D6 m) (by intro heq; simp only [Prod.mk.injEq] at heq; omega)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨51547 + 10 * j, by
        simp only [Prod.mk.injEq, true_and]; omega⟩)))))),
        stepStar_stepPlus (macro_E13 j) (by intro heq; simp only [Prod.mk.injEq] at heq; omega)⟩
  · exact Or.inl rfl

end Sz23_694_unofficial_661
