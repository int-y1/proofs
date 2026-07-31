import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #190: [14/15, 9/77, 125/7, 121/2, 49/11]

Vector representation:
```
 1 -1 -1  1  0
 0  2  0 -1 -1
 0  0  3 -1  0
-1  0  0  0  2
 0  0  0  2 -1
```

This Fractran program doesn't halt.

The orbit passes through canonical states `(a,0,c,0,0)`. The induced map has two
regimes: a clean "escalator" when `c ≥ 2a-2` (`a ↦ 4a-2`, `c ↦ c+2a+5`), and a
more involved regime-2 macro when `c < 2a-2` that would reach a dead state exactly
when `c ≡ a (mod 3)`. Tracking the gap `g = c - a` shows that after a finite
bootstrap the orbit settles into a clean two-macro cycle between the families
`D6(a) = (a,0,2a+6,0,0)` and `E13(a) = (a,0,a+13,0,0)`, in which every regime-2
state has `c - a ≡ 2 (mod 3)` — never the halting residue `0`. Hence the machine
runs forever. The proof establishes the two family macros plus a finite bootstrap
`(1,0)→(2,7)→(6,16)→(22,33)→(135,273)→(538,548)→D6(2712)` and closes with
`progress_nonhalt`.

Author: Claude (Opus 4.8)
Tokens used: 270092
-/

namespace Sz23_694_unofficial_190

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+2, e⟩
  | _ => none

/-! ## Single-step helper lemmas -/

theorem sR5a (c e : ℕ) : ((0, 0, c, 0, e + 1) : Q) [fm]⊢ (0, 0, c, 2, e) := rfl
theorem sR5b (b e : ℕ) : ((0, b, 0, 0, e + 1) : Q) [fm]⊢ (0, b, 0, 2, e) := by
  rcases b with _ | b <;> rfl
theorem sR2c (a c d e : ℕ) : ((a, 0, c, d + 1, e + 1) : Q) [fm]⊢ (a, 2, c, d, e) := by
  rcases a with _ | a <;> rfl
theorem sR1 (a d e : ℕ) : ((a, 2, 1, d, e) : Q) [fm]⊢ (a + 1, 1, 0, d + 1, e) := by
  rcases a with _ | a <;> rfl
theorem sR2b (b d e : ℕ) : ((0, b, 0, d + 1, e + 1) : Q) [fm]⊢ (0, b + 2, 0, d, e) := by
  rcases b with _ | b <;> rfl

/-! ## Phase lemmas -/

/-- Drain register `a` into `e` via R4 (needs `b = 0`, `d = 0`). -/
theorem r4drain_b0 (C : ℕ) : ∀ A E, ((A, 0, C, 0, E) : Q) [fm]⊢* (0, 0, C, 0, E + 2 * A) := by
  intro A
  induction A with
  | zero => intro E; rw [show E + 2 * 0 = E from by ring]; finish
  | succ A ih =>
    intro E
    step fm
    rw [show E + 2 * (A + 1) = (E + 2) + 2 * A from by ring]
    exact ih (E + 2)

/-- Drain register `a` into `e` via R4 (needs `c = 0`, `d = 0`; `b` untouched). -/
theorem r4drain_c0 (B : ℕ) : ∀ A E, ((A, B, 0, 0, E) : Q) [fm]⊢* (0, B, 0, 0, E + 2 * A) := by
  intro A
  induction A with
  | zero => intro E; rw [show E + 2 * 0 = E from by ring]; finish
  | succ A ih =>
    intro E
    step fm
    rw [show E + 2 * (A + 1) = (E + 2) + 2 * A from by ring]
    exact ih (E + 2)

/-- The `R2 R1 R1` block chain: each block does `a+=2, c-=2, d+=1, e-=1`. -/
theorem blocks : ∀ K A C D E,
    ((A, 0, C + 2 * K, D + 1, E + K) : Q) [fm]⊢* (A + 2 * K, 0, C, D + 1 + K, E) := by
  intro K
  induction K with
  | zero =>
    intro A C D E
    rw [show C + 2 * 0 = C from by ring, show A + 2 * 0 = A from by ring,
      show D + 1 + 0 = D + 1 from by ring, show E + 0 = E from by ring]
    finish
  | succ K ih =>
    intro A C D E
    rw [show C + 2 * (K + 1) = (C + 2 * K) + 2 from by ring,
      show E + (K + 1) = (E + K) + 1 from by ring]
    step fm; step fm; step fm
    rw [show A + 2 * (K + 1) = (A + 2) + 2 * K from by ring,
      show D + 1 + (K + 1) = (D + 1) + 1 + K from by ring]
    exact ih (A + 2) C (D + 1) E

/-- Drain `e` into `b` (with `c = 0`), `e ≤ d`: leaves `d - e` in `d`. -/
theorem r2drain_e : ∀ E A B D,
    ((A, B, 0, D + E, E) : Q) [fm]⊢* (A, B + 2 * E, 0, D, 0) := by
  intro E
  induction E with
  | zero =>
    intro A B D
    rw [show D + 0 = D from by ring, show B + 2 * 0 = B from by ring]
    finish
  | succ E ih =>
    intro A B D
    rw [show D + (E + 1) = (D + E) + 1 from by ring]
    step fm
    rw [show B + 2 * (E + 1) = (B + 2) + 2 * E from by ring]
    exact ih A (B + 2) D

/-- Drain `d` into `b` (with `c = 0`), `d ≤ e`: leaves `e - d` in `e`. -/
theorem r2drain_d : ∀ D A B E,
    ((A, B, 0, D, E + D) : Q) [fm]⊢* (A, B + 2 * D, 0, 0, E) := by
  intro D
  induction D with
  | zero =>
    intro A B E
    rw [show E + 0 = E from by ring, show B + 2 * 0 = B from by ring]
    finish
  | succ D ih =>
    intro A B E
    rw [show E + (D + 1) = (E + D) + 1 from by ring]
    step fm
    rw [show B + 2 * (D + 1) = (B + 2) + 2 * D from by ring]
    exact ih A (B + 2) E

/-- The `R5 R2 R2` chain (with `a = c = 0`): each round does `b+=4, e-=3`. -/
theorem r5r2r2 : ∀ K B E,
    ((0, B, 0, 0, E + 3 * K) : Q) [fm]⊢* (0, B + 4 * K, 0, 0, E) := by
  intro K
  induction K with
  | zero =>
    intro B E
    rw [show E + 3 * 0 = E from by ring, show B + 4 * 0 = B from by ring]
    finish
  | succ K ih =>
    intro B E
    rw [show E + 3 * (K + 1) = ((E + 3 * K) + 2) + 1 from by ring]
    step fm; step fm; step fm
    rw [show B + 4 * (K + 1) = (B + 4) + 4 * K from by ring]
    exact ih (B + 4) E

/-- Tail drain: `R1`/`R3` interleave (with `e = 0`), preserving `a + 3b + c + 3d`,
terminating at `b = d = 0`. Strong induction on `3b + d`. -/
theorem tailD : ∀ n A B C D, 3 * B + D = n → (B = 0 ∨ 1 ≤ C ∨ 1 ≤ D) →
    ((A, B, C, D, 0) : Q) [fm]⊢* (A + B, 0, 2 * B + C + 3 * D, 0, 0) := by
  intro n
  induction' n using Nat.strongRecOn with n ih
  intro A B C D hn hcond
  rcases B with _ | B
  · -- B = 0
    rcases D with _ | D
    · -- D = 0 : base case
      rw [show A + 0 = A from by ring, show 2 * 0 + C + 3 * 0 = C from by ring]
      finish
    · -- D + 1 : R3
      subst hn
      step fm
      have key := ih D (by omega) A 0 (C + 3) D (by omega) (Or.inl rfl)
      rw [show A + 0 = A + 0 from rfl, show 2 * 0 + C + 3 * (D + 1) = 2 * 0 + (C + 3) + 3 * D from by ring]
      exact key
  · -- B + 1
    rcases C with _ | C
    · rcases D with _ | D
      · -- B+1, 0, 0 : contradiction
        exfalso; rcases hcond with h | h | h <;> omega
      · -- B+1, 0, D+1 : R3
        subst hn
        step fm
        have key := ih (3 * (B + 1) + D) (by omega) A (B + 1) 3 D rfl (Or.inr (Or.inl (by omega)))
        rw [show 2 * (B + 1) + 0 + 3 * (D + 1) = 2 * (B + 1) + 3 + 3 * D from by ring]
        exact key
    · -- B+1, C+1, D : R1
      subst hn
      step fm
      have key := ih (3 * B + (D + 1)) (by omega) (A + 1) B C (D + 1) rfl (Or.inr (Or.inr (by omega)))
      rw [show A + (B + 1) = (A + 1) + B from by ring,
        show 2 * (B + 1) + (C + 1) + 3 * D = 2 * B + C + 3 * (D + 1) from by ring]
      exact key

/-! ## Macros -/

theorem macro_D6 (m : ℕ) :
    ((2712 + m, 0, 5430 + 2 * m, 0, 0) : Q) [fm]⊢* (10846 + 4 * m, 0, 10859 + 4 * m, 0, 0) := by
  -- Ph1: R4-drain a into e
  apply stepStar_trans (c₂ := ((0, 0, 5430 + 2 * m, 0, 5424 + 2 * m) : Q))
  · have h := r4drain_b0 (5430 + 2 * m) (2712 + m) 0
    rw [show (0 : ℕ) + 2 * (2712 + m) = 5424 + 2 * m from by ring] at h
    exact h
  -- Ph2: R5
  apply stepStar_trans (c₂ := ((0, 0, 5430 + 2 * m, 2, 5423 + 2 * m) : Q))
  · refine step_stepStar ?_
    rw [show (5424 : ℕ) + 2 * m = (5423 + 2 * m) + 1 from by ring]
    exact sR5a _ _
  -- Ph3: blocks (K = 2715 + m)
  apply stepStar_trans (c₂ := ((5430 + 2 * m, 0, 0, 2717 + m, 2708 + m) : Q))
  · have h := blocks (2715 + m) 0 0 1 (2708 + m)
    rw [show (0 : ℕ) + 2 * (2715 + m) = 5430 + 2 * m from by ring,
      show (1 : ℕ) + 1 + (2715 + m) = 2717 + m from by ring,
      show (1 : ℕ) + 1 = 2 from by ring,
      show (2708 + m) + (2715 + m) = 5423 + 2 * m from by ring] at h
    exact h
  -- Ph4: drain e into b (e ≤ d)
  apply stepStar_trans (c₂ := ((5430 + 2 * m, 5416 + 2 * m, 0, 9, 0) : Q))
  · have h := r2drain_e (2708 + m) (5430 + 2 * m) 0 9
    rw [show (9 : ℕ) + (2708 + m) = 2717 + m from by ring,
      show (0 : ℕ) + 2 * (2708 + m) = 5416 + 2 * m from by ring] at h
    exact h
  -- Tail
  have h := tailD (3 * (5416 + 2 * m) + 9) (5430 + 2 * m) (5416 + 2 * m) 0 9 rfl
    (Or.inr (Or.inr (by omega)))
  rw [show (5430 + 2 * m) + (5416 + 2 * m) = 10846 + 4 * m from by ring,
    show 2 * (5416 + 2 * m) + 0 + 3 * 9 = 10859 + 4 * m from by ring] at h
  exact h

theorem macro_E13 (j : ℕ) :
    ((10846 + 2 * j, 0, 10859 + 2 * j, 0, 0) : Q) [fm]⊢*
      (54259 + 10 * j, 0, 108524 + 20 * j, 0, 0) := by
  -- Ph1: R4-drain a into e
  apply stepStar_trans (c₂ := ((0, 0, 10859 + 2 * j, 0, 21692 + 4 * j) : Q))
  · have h := r4drain_b0 (10859 + 2 * j) (10846 + 2 * j) 0
    rw [show (0 : ℕ) + 2 * (10846 + 2 * j) = 21692 + 4 * j from by ring] at h
    exact h
  -- Ph2: R5
  apply stepStar_trans (c₂ := ((0, 0, 10859 + 2 * j, 2, 21691 + 4 * j) : Q))
  · refine step_stepStar ?_
    rw [show (21692 : ℕ) + 4 * j = (21691 + 4 * j) + 1 from by ring]
    exact sR5a _ _
  -- Ph3: blocks (K = 5429 + j)
  apply stepStar_trans (c₂ := ((10858 + 2 * j, 0, 1, 5431 + j, 16262 + 3 * j) : Q))
  · have h := blocks (5429 + j) 0 1 1 (16262 + 3 * j)
    rw [show (1 : ℕ) + 2 * (5429 + j) = 10859 + 2 * j from by ring,
      show (0 : ℕ) + 2 * (5429 + j) = 10858 + 2 * j from by ring,
      show (1 : ℕ) + 1 + (5429 + j) = 5431 + j from by ring,
      show (1 : ℕ) + 1 = 2 from by ring,
      show (16262 + 3 * j) + (5429 + j) = 21691 + 4 * j from by ring] at h
    exact h
  -- Ph3b: R2 then R1
  apply stepStar_trans (c₂ := ((10858 + 2 * j, 2, 1, 5430 + j, 16261 + 3 * j) : Q))
  · refine step_stepStar ?_
    rw [show (5431 : ℕ) + j = (5430 + j) + 1 from by ring,
      show (16262 : ℕ) + 3 * j = (16261 + 3 * j) + 1 from by ring]
    exact sR2c _ _ _ _
  apply stepStar_trans (c₂ := ((10859 + 2 * j, 1, 0, 5431 + j, 16261 + 3 * j) : Q))
  · refine step_stepStar ?_
    rw [show (10859 : ℕ) + 2 * j = (10858 + 2 * j) + 1 from by ring,
      show (5431 : ℕ) + j = (5430 + j) + 1 from by ring]
    exact sR1 _ _ _
  -- Ph4: drain d into b (d ≤ e)
  apply stepStar_trans (c₂ := ((10859 + 2 * j, 10863 + 2 * j, 0, 0, 10830 + 2 * j) : Q))
  · have h := r2drain_d (5431 + j) (10859 + 2 * j) 1 (10830 + 2 * j)
    rw [show (10830 + 2 * j) + (5431 + j) = 16261 + 3 * j from by ring,
      show (1 : ℕ) + 2 * (5431 + j) = 10863 + 2 * j from by ring] at h
    exact h
  -- Ph5: R4-drain a into e (c = 0)
  apply stepStar_trans (c₂ := ((0, 10863 + 2 * j, 0, 0, 32548 + 6 * j) : Q))
  · have h := r4drain_c0 (10863 + 2 * j) (10859 + 2 * j) (10830 + 2 * j)
    rw [show (10830 + 2 * j) + 2 * (10859 + 2 * j) = 32548 + 6 * j from by ring] at h
    exact h
  -- Ph6: R5 R2 R2 chain (K = 10849 + 2j)
  apply stepStar_trans (c₂ := ((0, 54259 + 10 * j, 0, 0, 1) : Q))
  · have h := r5r2r2 (10849 + 2 * j) (10863 + 2 * j) 1
    rw [show (1 : ℕ) + 3 * (10849 + 2 * j) = 32548 + 6 * j from by ring,
      show (10863 + 2 * j) + 4 * (10849 + 2 * j) = 54259 + 10 * j from by ring] at h
    exact h
  -- final R5
  apply stepStar_trans (c₂ := ((0, 54259 + 10 * j, 0, 2, 0) : Q))
  · exact step_stepStar (sR5b _ _)
  -- Tail
  have h := tailD (3 * (54259 + 10 * j) + 2) 0 (54259 + 10 * j) 0 2 rfl
    (Or.inr (Or.inr (by omega)))
  rw [show (0 : ℕ) + (54259 + 10 * j) = 54259 + 10 * j from by ring,
    show 2 * (54259 + 10 * j) + 0 + 3 * 2 = 108524 + 20 * j from by ring] at h
  exact h

theorem boot4 : ((22, 0, 33, 0, 0) : Q) [fm]⊢* (135, 0, 273, 0, 0) := by
  apply stepStar_trans (c₂ := ((0, 0, 33, 0, 44) : Q)); · exact r4drain_b0 33 22 0
  apply stepStar_trans (c₂ := ((0, 0, 33, 2, 43) : Q)); · exact step_stepStar (sR5a 33 43)
  apply stepStar_trans (c₂ := ((32, 0, 1, 18, 27) : Q)); · exact blocks 16 0 1 1 27
  apply stepStar_trans (c₂ := ((32, 2, 1, 17, 26) : Q)); · exact step_stepStar (sR2c 32 1 17 26)
  apply stepStar_trans (c₂ := ((33, 1, 0, 18, 26) : Q)); · exact step_stepStar (sR1 32 17 26)
  apply stepStar_trans (c₂ := ((33, 37, 0, 0, 8) : Q)); · exact r2drain_d 18 33 1 8
  apply stepStar_trans (c₂ := ((0, 37, 0, 0, 74) : Q)); · exact r4drain_c0 37 33 8
  apply stepStar_trans (c₂ := ((0, 133, 0, 0, 2) : Q)); · exact r5r2r2 24 37 2
  apply stepStar_trans (c₂ := ((0, 133, 0, 2, 1) : Q)); · exact step_stepStar (sR5b 133 1)
  apply stepStar_trans (c₂ := ((0, 135, 0, 1, 0) : Q)); · exact step_stepStar (sR2b 133 1 0)
  exact tailD (3 * 135 + 1) 0 135 0 1 rfl (Or.inr (Or.inr (by omega)))

theorem boot5 : ((135, 0, 273, 0, 0) : Q) [fm]⊢* (538, 0, 548, 0, 0) := by
  apply stepStar_trans (c₂ := ((0, 0, 273, 0, 270) : Q)); · exact r4drain_b0 273 135 0
  apply stepStar_trans (c₂ := ((0, 0, 273, 2, 269) : Q)); · exact step_stepStar (sR5a 273 269)
  apply stepStar_trans (c₂ := ((272, 0, 1, 138, 133) : Q)); · exact blocks 136 0 1 1 133
  apply stepStar_trans (c₂ := ((272, 2, 1, 137, 132) : Q)); · exact step_stepStar (sR2c 272 1 137 132)
  apply stepStar_trans (c₂ := ((273, 1, 0, 138, 132) : Q)); · exact step_stepStar (sR1 272 137 132)
  apply stepStar_trans (c₂ := ((273, 265, 0, 6, 0) : Q)); · exact r2drain_e 132 273 1 6
  exact tailD (3 * 265 + 6) 273 265 0 6 rfl (Or.inr (Or.inr (by omega)))

theorem boot6 : ((538, 0, 548, 0, 0) : Q) [fm]⊢* (2712, 0, 5430, 0, 0) := by
  apply stepStar_trans (c₂ := ((0, 0, 548, 0, 1076) : Q)); · exact r4drain_b0 548 538 0
  apply stepStar_trans (c₂ := ((0, 0, 548, 2, 1075) : Q)); · exact step_stepStar (sR5a 548 1075)
  apply stepStar_trans (c₂ := ((548, 0, 0, 276, 801) : Q)); · exact blocks 274 0 0 1 801
  apply stepStar_trans (c₂ := ((548, 552, 0, 0, 525) : Q)); · exact r2drain_d 276 548 0 525
  apply stepStar_trans (c₂ := ((0, 552, 0, 0, 1621) : Q)); · exact r4drain_c0 552 548 525
  apply stepStar_trans (c₂ := ((0, 2712, 0, 0, 1) : Q)); · exact r5r2r2 540 552 1
  apply stepStar_trans (c₂ := ((0, 2712, 0, 2, 0) : Q)); · exact step_stepStar (sR5b 2712 0)
  exact tailD (3 * 2712 + 2) 0 2712 0 2 rfl (Or.inr (Or.inr (by omega)))

theorem boot1 : ((1, 0, 0, 0, 0) : Q) [fm]⊢* (2, 0, 7, 0, 0) := by execute fm 8
theorem boot2 : ((2, 0, 7, 0, 0) : Q) [fm]⊢* (6, 0, 16, 0, 0) := by execute fm 17
theorem boot3 : ((6, 0, 16, 0, 0) : Q) [fm]⊢* (22, 0, 33, 0, 0) := by execute fm 53

/-- The closed non-halting invariant: the finite bootstrap prefix together with the
two steady families `D6` and `E13`. -/
def P (q : Q) : Prop :=
  q = (1, 0, 0, 0, 0) ∨ q = (2, 0, 7, 0, 0) ∨ q = (6, 0, 16, 0, 0) ∨
  q = (22, 0, 33, 0, 0) ∨ q = (135, 0, 273, 0, 0) ∨ q = (538, 0, 548, 0, 0) ∨
  (∃ m, q = (2712 + m, 0, 5430 + 2 * m, 0, 0)) ∨
  (∃ j, q = (10846 + 2 * j, 0, 10859 + 2 * j, 0, 0))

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
        simp only [Prod.mk.injEq, and_true, true_and]; omega⟩)))))),
        stepStar_stepPlus (macro_D6 m) (by intro heq; simp only [Prod.mk.injEq] at heq; omega)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨51547 + 10 * j, by
        simp only [Prod.mk.injEq, and_true, true_and]; omega⟩)))))),
        stepStar_stepPlus (macro_E13 j) (by intro heq; simp only [Prod.mk.injEq] at heq; omega)⟩
  · exact Or.inl rfl

end Sz23_694_unofficial_190
