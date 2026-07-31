import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #68: [1/45, 14/5, 5/847, 43923/2, 7/11]

Vector representation:
```
 0 -2 -1  0  0
 1  0 -1  1  0
 0  0  1 -1 -2
-1  1  0  0  4
 0  0  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, r, 0, 0, e)` with a
carry bit `r ∈ {0, 1}` (registers `a`, `c`, `d` empty).  Restricting to a single
value of `r` the index map looks Collatz-like, but on the *full* family the machine
advances by a clean affine odometer depending only on `(r, e mod 4)`: writing
`e = 4·k + j`, every canonical state steps to another canonical state whose `e`
grows by a factor `≈ 5/4`, with `r` toggled by a fixed rule.  Since `e` never
collapses below the threshold (`e ≥ 3` when `r = 0`, `e ≥ 4` when `r = 1`), the
machine runs forever.

## Proof structure

Each canonical macro-step `(0,r,0,0,e) ⊢⁺ (0,r',0,0,e')` decomposes into:

* **Opening + climb** (`climb0`/`climb1`): `R5`,`R3` then the `R2,R3` growth chain
  moves `e` into the accumulator `a`.
* **Cap** (inside `reach_r?_odd`/`reach_r?_even`): a short fixed sequence that lands
  on a peak `(M, 0, 0, 0, f)` with `f ∈ {2, 3}`.
* **Peak drain** (`peakdrain` = `r4drain` then `drain`): `R4` moves `a` into `b`,
  then `R5,R3,R1` rounds halve `b` back down, restoring the canonical form.

`macro_r?_?` assemble these for every residue class, `advance` dispatches on
`(r, e mod 4)`, and `progress_nonhalt` turns the covered transition table into
`¬halts`.

Author: Claude Opus 4.8
Tokens used: 177583
-/

namespace Sz23_694_unofficial_68

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+2⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+4⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Climb chain with `b = 0` (`R2,R3` repeated): each pair moves two units of `e`
into one unit of `a`. -/
theorem climb0 : ∀ m a x, (⟨a, 0, 1, 0, 2 * m + x⟩ : Q) [fm]⊢* ⟨a + m, 0, 1, 0, x⟩ := by
  intro m; induction m with
  | zero => intro a x; rw [show 2 * 0 + x = x from by ring, show a + 0 = a from by ring]; finish
  | succ m ih =>
    intro a x
    rw [show 2 * (m + 1) + x = (2 * m + x) + 2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a + 1) x)
    rw [show a + 1 + m = a + (m + 1) from by ring]; finish

/-- Climb chain with `b = 1`. -/
theorem climb1 : ∀ m a x, (⟨a, 1, 1, 0, 2 * m + x⟩ : Q) [fm]⊢* ⟨a + m, 1, 1, 0, x⟩ := by
  intro m; induction m with
  | zero => intro a x; rw [show 2 * 0 + x = x from by ring, show a + 0 = a from by ring]; finish
  | succ m ih =>
    intro a x
    rw [show 2 * (m + 1) + x = (2 * m + x) + 2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a + 1) x)
    rw [show a + 1 + m = a + (m + 1) from by ring]; finish

/-- `a`-drain (`R4` repeated): all of `a` is moved into `b`, four units of `e` each. -/
theorem r4drain : ∀ A b f, (⟨A, b, 0, 0, f⟩ : Q) [fm]⊢* ⟨0, b + A, 0, 0, f + 4 * A⟩ := by
  intro A; induction A with
  | zero => intro b f; rw [show b + 0 = b from by ring, show f + 4 * 0 = f from by ring]; finish
  | succ A ih =>
    intro b f
    step fm
    apply stepStar_trans (ih (b + 1) (f + 4))
    rw [show b + 1 + A = b + (A + 1) from by ring,
      show f + 4 + 4 * A = f + 4 * (A + 1) from by ring]; finish

/-- `b`-drain cascade (`R5,R3,R1` rounds): each round removes two units of `b` and
three units of `e`, halving `b` back down to its residue. -/
theorem drain : ∀ n b E, (⟨0, 2 * n + b, 0, 0, E + 3 * n⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, E⟩ := by
  intro n; induction n with
  | zero => intro b E; rw [show 2 * 0 + b = b from by ring, show E + 3 * 0 = E from by ring]; finish
  | succ n ih =>
    intro b E
    rw [show 2 * (n + 1) + b = (2 * n + b) + 2 from by ring,
      show E + 3 * (n + 1) = (E + 3 * n) + 3 from by ring]
    step fm; step fm; step fm
    exact ih b E

/-- Peak drain: from a peak `(M, 0, 0, 0, f)` (`M = 2·nd + s`) run `r4drain` then the
`b`-cascade to reach the canonical `(0, s, 0, 0, f + 5·nd + 4·s)`. -/
theorem peakdrain : ∀ nd s f,
    (⟨2 * nd + s, 0, 0, 0, f⟩ : Q) [fm]⊢* ⟨0, s, 0, 0, f + 5 * nd + 4 * s⟩ := by
  intro nd s f
  apply stepStar_trans (r4drain (2 * nd + s) 0 f)
  rw [show 0 + (2 * nd + s) = 2 * nd + s from by ring,
    show f + 4 * (2 * nd + s) = (f + 5 * nd + 4 * s) + 3 * nd from by ring]
  exact drain nd s (f + 5 * nd + 4 * s)

/-- Reach a peak from `r = 1`, odd `e = 2A+3`: land on `(A, 0, 0, 0, 2)`. -/
theorem reach_r1_odd (A : ℕ) : (⟨0, 1, 0, 0, 2 * A + 3⟩ : Q) [fm]⊢⁺ ⟨A, 0, 0, 0, 2⟩ := by
  step fm; step fm
  apply stepStar_trans (climb1 A 0 0)
  rw [show 0 + A = A from by ring]
  step fm; step fm; step fm; step fm; finish

/-- Reach a peak from `r = 1`, even `e = 2A+4`: land on `(A, 0, 0, 0, 3)`. -/
theorem reach_r1_even (A : ℕ) : (⟨0, 1, 0, 0, 2 * A + 4⟩ : Q) [fm]⊢⁺ ⟨A, 0, 0, 0, 3⟩ := by
  step fm; step fm
  apply stepStar_trans (climb1 A 0 1)
  rw [show 0 + A = A from by ring]
  step fm; step fm; step fm; step fm; finish

/-- Reach a peak from `r = 0`, odd `e = 2A+3`: land on `(A+1, 0, 0, 0, 2)`. -/
theorem reach_r0_odd (A : ℕ) : (⟨0, 0, 0, 0, 2 * A + 3⟩ : Q) [fm]⊢⁺ ⟨A + 1, 0, 0, 0, 2⟩ := by
  step fm; step fm
  apply stepStar_trans (climb0 A 0 0)
  rw [show 0 + A = A from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Reach a peak from `r = 0`, even `e = 2A+4`: land on `(A+1, 0, 0, 0, 3)`. -/
theorem reach_r0_even (A : ℕ) : (⟨0, 0, 0, 0, 2 * A + 4⟩ : Q) [fm]⊢⁺ ⟨A + 1, 0, 0, 0, 3⟩ := by
  step fm; step fm
  apply stepStar_trans (climb0 A 0 1)
  rw [show 0 + A = A from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Canonical advance `r = 0`, `e ≡ 3 (mod 4)`: `4n+3 ↦ (r'=1) 5n+6`. -/
theorem macro_r0_a (n : ℕ) : (⟨0, 0, 0, 0, 4 * n + 3⟩ : Q) [fm]⊢⁺ ⟨0, 1, 0, 0, 5 * n + 6⟩ := by
  rw [show 4 * n + 3 = 2 * (2 * n) + 3 from by ring]
  apply stepPlus_stepStar_stepPlus (reach_r0_odd (2 * n))
  rw [show 5 * n + 6 = 2 + 5 * n + 4 * 1 from by ring]
  exact peakdrain n 1 2

/-- Canonical advance `r = 0`, `e ≡ 0 (mod 4)`: `4n+4 ↦ (r'=1) 5n+7`. -/
theorem macro_r0_b (n : ℕ) : (⟨0, 0, 0, 0, 4 * n + 4⟩ : Q) [fm]⊢⁺ ⟨0, 1, 0, 0, 5 * n + 7⟩ := by
  rw [show 4 * n + 4 = 2 * (2 * n) + 4 from by ring]
  apply stepPlus_stepStar_stepPlus (reach_r0_even (2 * n))
  rw [show 5 * n + 7 = 3 + 5 * n + 4 * 1 from by ring]
  exact peakdrain n 1 3

/-- Canonical advance `r = 0`, `e ≡ 1 (mod 4)`: `4n+5 ↦ (r'=0) 5n+7`. -/
theorem macro_r0_c (n : ℕ) : (⟨0, 0, 0, 0, 4 * n + 5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 5 * n + 7⟩ := by
  rw [show 4 * n + 5 = 2 * (2 * n + 1) + 3 from by ring]
  apply stepPlus_stepStar_stepPlus (reach_r0_odd (2 * n + 1))
  rw [show 5 * n + 7 = 2 + 5 * (n + 1) + 4 * 0 from by ring]
  exact peakdrain (n + 1) 0 2

/-- Canonical advance `r = 0`, `e ≡ 2 (mod 4)`: `4n+6 ↦ (r'=0) 5n+8`. -/
theorem macro_r0_d (n : ℕ) : (⟨0, 0, 0, 0, 4 * n + 6⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 5 * n + 8⟩ := by
  rw [show 4 * n + 6 = 2 * (2 * n + 1) + 4 from by ring]
  apply stepPlus_stepStar_stepPlus (reach_r0_even (2 * n + 1))
  rw [show 5 * n + 8 = 3 + 5 * (n + 1) + 4 * 0 from by ring]
  exact peakdrain (n + 1) 0 3

/-- Canonical advance `r = 1`, `e ≡ 0 (mod 4)`: `4n+4 ↦ (r'=0) 5n+3`. -/
theorem macro_r1_a (n : ℕ) : (⟨0, 1, 0, 0, 4 * n + 4⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 5 * n + 3⟩ := by
  rw [show 4 * n + 4 = 2 * (2 * n) + 4 from by ring]
  apply stepPlus_stepStar_stepPlus (reach_r1_even (2 * n))
  rw [show 5 * n + 3 = 3 + 5 * n + 4 * 0 from by ring]
  exact peakdrain n 0 3

/-- Canonical advance `r = 1`, `e ≡ 1 (mod 4)`: `4n+5 ↦ (r'=1) 5n+6`. -/
theorem macro_r1_b (n : ℕ) : (⟨0, 1, 0, 0, 4 * n + 5⟩ : Q) [fm]⊢⁺ ⟨0, 1, 0, 0, 5 * n + 6⟩ := by
  rw [show 4 * n + 5 = 2 * (2 * n + 1) + 3 from by ring]
  apply stepPlus_stepStar_stepPlus (reach_r1_odd (2 * n + 1))
  rw [show 5 * n + 6 = 2 + 5 * n + 4 * 1 from by ring]
  exact peakdrain n 1 2

/-- Canonical advance `r = 1`, `e ≡ 2 (mod 4)`: `4n+6 ↦ (r'=1) 5n+7`. -/
theorem macro_r1_c (n : ℕ) : (⟨0, 1, 0, 0, 4 * n + 6⟩ : Q) [fm]⊢⁺ ⟨0, 1, 0, 0, 5 * n + 7⟩ := by
  rw [show 4 * n + 6 = 2 * (2 * n + 1) + 4 from by ring]
  apply stepPlus_stepStar_stepPlus (reach_r1_even (2 * n + 1))
  rw [show 5 * n + 7 = 3 + 5 * n + 4 * 1 from by ring]
  exact peakdrain n 1 3

/-- Canonical advance `r = 1`, `e ≡ 3 (mod 4)`: `4n+7 ↦ (r'=0) 5n+7`. -/
theorem macro_r1_d (n : ℕ) : (⟨0, 1, 0, 0, 4 * n + 7⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 5 * n + 7⟩ := by
  rw [show 4 * n + 7 = 2 * (2 * n + 2) + 3 from by ring]
  apply stepPlus_stepStar_stepPlus (reach_r1_odd (2 * n + 2))
  rw [show 5 * n + 7 = 2 + 5 * (n + 1) + 4 * 0 from by ring]
  exact peakdrain (n + 1) 0 2

/-- Every canonical state `(0,r,0,0,e)` with `r ≤ 1` and `3 + r ≤ e` advances to
another such canonical state. -/
theorem advance (r e : ℕ) (hr : r ≤ 1) (he : 3 + r ≤ e) :
    ∃ r' e', r' ≤ 1 ∧ 3 + r' ≤ e' ∧ (⟨0, r, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, r', 0, 0, e'⟩ := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 4 ∧ e = 4 * k + j :=
    ⟨e / 4, e % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod e 4).symm⟩
  interval_cases r <;> interval_cases j
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (n + 1) + 0 = 4 * n + 4 from by ring]
    exact ⟨1, 5 * n + 7, by omega, by omega, macro_r0_b n⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (n + 1) + 1 = 4 * n + 5 from by ring]
    exact ⟨0, 5 * n + 7, by omega, by omega, macro_r0_c n⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (n + 1) + 2 = 4 * n + 6 from by ring]
    exact ⟨0, 5 * n + 8, by omega, by omega, macro_r0_d n⟩
  · exact ⟨1, 5 * k + 6, by omega, by omega, macro_r0_a k⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (n + 1) + 0 = 4 * n + 4 from by ring]
    exact ⟨0, 5 * n + 3, by omega, by omega, macro_r1_a n⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (n + 1) + 1 = 4 * n + 5 from by ring]
    exact ⟨1, 5 * n + 6, by omega, by omega, macro_r1_b n⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (n + 1) + 2 = 4 * n + 6 from by ring]
    exact ⟨1, 5 * n + 7, by omega, by omega, macro_r1_c n⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (n + 1) + 3 = 4 * n + 7 from by ring]
    exact ⟨0, 5 * n + 7, by omega, by omega, macro_r1_d n⟩

/-- Opening: `c₀` reaches the first canonical state `(0,1,0,0,4)` via a single `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 1, 0, 0, 4⟩ : Q) := by
  execute fm 1

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ r e, r ≤ 1 ∧ 3 + r ≤ e ∧ q = (⟨0, r, 0, 0, e⟩ : Q))
  · rintro q ⟨r, e, hr, he, rfl⟩
    obtain ⟨r', e', hr', he', htr⟩ := advance r e hr he
    exact ⟨⟨0, r', 0, 0, e'⟩, ⟨r', e', hr', he', rfl⟩, htr⟩
  · exact ⟨1, 4, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_68
