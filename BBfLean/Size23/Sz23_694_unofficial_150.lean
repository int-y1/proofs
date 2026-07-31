import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #150: [14/15, 1/1078, 9/2, 11/3, 250/11]

Vector representation:
```
 1 -1 -1  1  0
-1  0  0 -2 -1
-1  2  0  0  0
 0 -1  0  0  1
 1  0  3  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

After a short transient the orbit settles into the canonical family
`(0, 0, 0, d, e)` with the "gap" `g = e - d ∈ {1, 2}`. Tracking `g` as a small
carry turns the induced map into a clean piecewise-affine `×3/2` odometer, with
one macro per `(d mod 2, g)`:

* `d = 2m, g = 1` : `(0,0,0,2m,  2m+1) ⊢⁺ (0,0,0,3m+3, 3m+5)`
* `d = 2m, g = 2` : `(0,0,0,2m,  2m+2) ⊢⁺ (0,0,0,3m+1, 3m+3)`
* `d = 2m+1,g = 1` : `(0,0,0,2m+1,2m+2) ⊢⁺ (0,0,0,3m+2, 3m+3)`
* `d = 2m+1,g = 2` : `(0,0,0,2m+1,2m+3) ⊢⁺ (0,0,0,3m,   3m+1)`

Each macro decomposes into: a `R5,R2` drain of `d` into `c`, a turn-around, an
`e`-carry drain, a growth phase (proven by strong induction with conserved
quantities `2a+b+c` and `c+d`), and a `b`-drain. All four macros map the family
`{(0,0,0,d,e) : e-d ∈ {1,2}, d ≥ 3}` back into itself, so the family is closed
under `⊢⁺` and the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 172035
-/

namespace Sz23_694_unofficial_150

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+2, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c+3, d, e⟩
  | _ => none

/-- Drain phase: repeated `R5,R2` moves `2k` off `d,e` into `3k` on `c`. -/
theorem drain : ∀ k c d e, ((0,0,c,d+2*k,e+2*k):Q) [fm]⊢* (0,0,c+3*k,d,e) := by
  intro k; induction k with
  | zero => intro c d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro c d e
    rw [show d+2*(k+1) = (d+2*k)+1+1 from by ring,
        show e+2*(k+1) = (e+2*k)+1+1 from by ring]
    have s1 : ((0,0,c,(d+2*k)+1+1,(e+2*k)+1+1):Q) [fm]⊢ (1,0,c+3,(d+2*k)+1+1,(e+2*k)+1) := by
      simp [fm]
    have s2 : ((1,0,c+3,(d+2*k)+1+1,(e+2*k)+1):Q) [fm]⊢ (0,0,c+3,d+2*k,e+2*k) := by simp [fm]
    have comb := stepStar_trans (step_stepStar s1) (stepStar_trans (step_stepStar s2) (ih (c+3) d e))
    rwa [show (c+3)+3*k = c+3*(k+1) from by ring] at comb

/-- Carry drain with `d`-register pinned at `0`. -/
theorem edrain0 : ∀ n c, ((0,2,c+2*n,0,n):Q) [fm]⊢* (0,2,c,0,0) := by
  intro n; induction n with
  | zero => intro c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro c
    rw [show c+2*(n+1) = (c+2*n)+1+1 from by ring]
    have s1 : ((0,2,(c+2*n)+1+1,0,n+1):Q) [fm]⊢ (1,1,(c+2*n)+1,1,n+1) := by simp [fm]
    have s2 : ((1,1,(c+2*n)+1,1,n+1):Q) [fm]⊢ (2,0,c+2*n,2,n+1) := by simp [fm]
    have s3 : ((2,0,c+2*n,2,n+1):Q) [fm]⊢ (1,0,c+2*n,0,n) := by simp [fm]
    have s4 : ((1,0,c+2*n,0,n):Q) [fm]⊢ (0,2,c+2*n,0,n) := by simp [fm]
    exact stepStar_trans (step_stepStar s1) (stepStar_trans (step_stepStar s2)
      (stepStar_trans (step_stepStar s3) (stepStar_trans (step_stepStar s4) (ih c))))

/-- Carry drain with `d`-register pinned at `1`. -/
theorem edrain1 : ∀ n c, ((0,2,c+2*n,1,n):Q) [fm]⊢* (0,2,c,1,0) := by
  intro n; induction n with
  | zero => intro c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro c
    rw [show c+2*(n+1) = (c+2*n)+1+1 from by ring]
    have s1 : ((0,2,(c+2*n)+1+1,1,n+1):Q) [fm]⊢ (1,1,(c+2*n)+1,2,n+1) := by simp [fm]
    have s2 : ((1,1,(c+2*n)+1,2,n+1):Q) [fm]⊢ (2,0,c+2*n,3,n+1) := by simp [fm]
    have s3 : ((2,0,c+2*n,3,n+1):Q) [fm]⊢ (1,0,c+2*n,1,n) := by simp [fm]
    have s4 : ((1,0,c+2*n,1,n):Q) [fm]⊢ (0,2,c+2*n,1,n) := by simp [fm]
    exact stepStar_trans (step_stepStar s1) (stepStar_trans (step_stepStar s2)
      (stepStar_trans (step_stepStar s3) (stepStar_trans (step_stepStar s4) (ih c))))

/-- Growth + `a`-drain phase (rules `R1`,`R3`, with `e = 0`). Uses the conserved
quantities `2a+b+c` (`= B`) and `c+d` (`= D`); strong induction on `2c+a`. -/
theorem grow (B D : ℕ) : ∀ N, ∀ a b c d, 2*c+a = N → 2*a+b+c = B → c+d = D →
    (1 ≤ a ∨ 1 ≤ b ∨ c = 0) → ((a,b,c,d,0):Q) [fm]⊢* (0,B,0,D,0) := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b c d hN hB hD hlive
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have hbB : b = B := by omega
      have hdD : d = D := by omega
      subst hbB; subst hdD; finish
    · obtain ⟨a', rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
      have step : ((a'+1,b,0,d,0):Q) [fm]⊢ (a',b+2,0,d,0) := by simp [fm]
      exact stepStar_trans (step_stepStar step)
        (ih a' (by omega) a' (b+2) 0 d (by omega) (by omega) (by omega) (by omega))
  · obtain ⟨c', rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rcases Nat.eq_zero_or_pos a with ha | ha
      · exfalso; omega
      · obtain ⟨a', rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
        have step : ((a'+1,0,c'+1,d,0):Q) [fm]⊢ (a',2,c'+1,d,0) := by simp [fm]
        exact stepStar_trans (step_stepStar step)
          (ih (2*(c'+1)+a') (by omega) a' 2 (c'+1) d (by omega) (by omega) (by omega) (by omega))
    · obtain ⟨b', rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
      have step : ((a,b'+1,c'+1,d,0):Q) [fm]⊢ (a+1,b',c',d+1,0) := by simp [fm]
      exact stepStar_trans (step_stepStar step)
        (ih (2*c'+(a+1)) (by omega) (a+1) b' c' (d+1) (by omega) (by omega) (by omega) (by omega))

/-- `b`-drain phase: `R4` transfers all of `b` onto `e`. -/
theorem bdrain : ∀ B e D, ((0,B,0,D,e):Q) [fm]⊢* (0,0,0,D,e+B) := by
  intro B; induction B with
  | zero => intro e D; simp only [Nat.add_zero]; finish
  | succ B ih =>
    intro e D
    have step : ((0,B+1,0,D,e):Q) [fm]⊢ (0,B,0,D,e+1) := by simp [fm]
    have comb := stepStar_trans (step_stepStar step) (ih (e+1) D)
    rwa [show (e+1)+B = e+(B+1) from by ring] at comb

/-- Macro for `d = 2m`, gap `1`. -/
theorem macro1 : ∀ m, ((0,0,0,2*m,2*m+1):Q) [fm]⊢⁺ (0,0,0,3*m+3,3*m+5) := by
  intro m
  have hdrain : ((0,0,0,2*m,2*m+1):Q) [fm]⊢* (0,0,3*m,0,1) := by
    have h := drain m 0 0 1
    simp only [Nat.zero_add] at h
    rwa [show (1:ℕ)+2*m = 2*m+1 from by ring] at h
  have s1 : ((0,0,3*m,0,1):Q) [fm]⊢ (1,0,3*m+3,0,0) := by simp [fm]
  have s2 : ((1,0,3*m+3,0,0):Q) [fm]⊢ (0,2,3*m+3,0,0) := by simp [fm]
  have hturn : ((0,0,3*m,0,1):Q) [fm]⊢⁺ (0,2,3*m+3,0,0) :=
    stepPlus_trans (step_stepPlus s1) (step_stepPlus s2)
  have hgrow : ((0,2,3*m+3,0,0):Q) [fm]⊢* (0,3*m+5,0,3*m+3,0) :=
    grow (3*m+5) (3*m+3) (2*(3*m+3)) 0 2 (3*m+3) 0 (by omega) (by omega) (by omega) (by omega)
  have hbd := bdrain (3*m+5) 0 (3*m+3)
  rw [Nat.zero_add] at hbd
  exact stepStar_stepPlus_stepPlus hdrain (stepPlus_stepStar_stepPlus hturn (stepStar_trans hgrow hbd))

/-- Macro for `d = 2m`, gap `2`. -/
theorem macro2 : ∀ m, ((0,0,0,2*m,2*m+2):Q) [fm]⊢⁺ (0,0,0,3*m+1,3*m+3) := by
  intro m
  have hdrain : ((0,0,0,2*m,2*m+2):Q) [fm]⊢* (0,0,3*m,0,2) := by
    have h := drain m 0 0 2
    simp only [Nat.zero_add] at h
    rwa [show (2:ℕ)+2*m = 2*m+2 from by ring] at h
  have s1 : ((0,0,3*m,0,2):Q) [fm]⊢ (1,0,3*m+3,0,1) := by simp [fm]
  have s2 : ((1,0,3*m+3,0,1):Q) [fm]⊢ (0,2,3*m+3,0,1) := by simp [fm]
  have hturn : ((0,0,3*m,0,2):Q) [fm]⊢⁺ (0,2,3*m+3,0,1) :=
    stepPlus_trans (step_stepPlus s1) (step_stepPlus s2)
  have hed : ((0,2,3*m+3,0,1):Q) [fm]⊢* (0,2,3*m+1,0,0) := by
    have h := edrain0 1 (3*m+1)
    rwa [show (3*m+1)+2*1 = 3*m+3 from by ring] at h
  have hgrow : ((0,2,3*m+1,0,0):Q) [fm]⊢* (0,3*m+3,0,3*m+1,0) :=
    grow (3*m+3) (3*m+1) (2*(3*m+1)) 0 2 (3*m+1) 0 (by omega) (by omega) (by omega) (by omega)
  have hbd := bdrain (3*m+3) 0 (3*m+1)
  rw [Nat.zero_add] at hbd
  exact stepStar_stepPlus_stepPlus hdrain
    (stepPlus_stepStar_stepPlus hturn (stepStar_trans hed (stepStar_trans hgrow hbd)))

/-- Macro for `d = 2m+1`, gap `1`. -/
theorem macro3 : ∀ m, ((0,0,0,2*m+1,2*m+2):Q) [fm]⊢⁺ (0,0,0,3*m+2,3*m+3) := by
  intro m
  have hdrain : ((0,0,0,2*m+1,2*m+2):Q) [fm]⊢* (0,0,3*m,1,2) := by
    have h := drain m 0 1 2
    simp only [Nat.zero_add] at h
    rwa [show (1:ℕ)+2*m = 2*m+1 from by ring, show (2:ℕ)+2*m = 2*m+2 from by ring] at h
  have s1 : ((0,0,3*m,1,2):Q) [fm]⊢ (1,0,3*m+3,1,1) := by simp [fm]
  have s2 : ((1,0,3*m+3,1,1):Q) [fm]⊢ (0,2,3*m+3,1,1) := by simp [fm]
  have hturn : ((0,0,3*m,1,2):Q) [fm]⊢⁺ (0,2,3*m+3,1,1) :=
    stepPlus_trans (step_stepPlus s1) (step_stepPlus s2)
  have hed : ((0,2,3*m+3,1,1):Q) [fm]⊢* (0,2,3*m+1,1,0) := by
    have h := edrain1 1 (3*m+1)
    rwa [show (3*m+1)+2*1 = 3*m+3 from by ring] at h
  have hgrow : ((0,2,3*m+1,1,0):Q) [fm]⊢* (0,3*m+3,0,3*m+2,0) :=
    grow (3*m+3) (3*m+2) (2*(3*m+1)) 0 2 (3*m+1) 1 (by omega) (by omega) (by omega) (by omega)
  have hbd := bdrain (3*m+3) 0 (3*m+2)
  rw [Nat.zero_add] at hbd
  exact stepStar_stepPlus_stepPlus hdrain
    (stepPlus_stepStar_stepPlus hturn (stepStar_trans hed (stepStar_trans hgrow hbd)))

/-- Macro for `d = 2m+1`, gap `2` (needs `m ≥ 1`). -/
theorem macro4 : ∀ m, 1 ≤ m → ((0,0,0,2*m+1,2*m+3):Q) [fm]⊢⁺ (0,0,0,3*m,3*m+1) := by
  intro m hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
  have hdrain : ((0,0,0,2*(m'+1)+1,2*(m'+1)+3):Q) [fm]⊢* (0,0,3*(m'+1),1,3) := by
    have h := drain (m'+1) 0 1 3
    simp only [Nat.zero_add] at h
    rwa [show (1:ℕ)+2*(m'+1) = 2*(m'+1)+1 from by ring,
         show (3:ℕ)+2*(m'+1) = 2*(m'+1)+3 from by ring] at h
  have s1 : ((0,0,3*(m'+1),1,3):Q) [fm]⊢ (1,0,3*(m'+1)+3,1,2) := by simp [fm]
  have s2 : ((1,0,3*(m'+1)+3,1,2):Q) [fm]⊢ (0,2,3*(m'+1)+3,1,2) := by simp [fm]
  have hturn : ((0,0,3*(m'+1),1,3):Q) [fm]⊢⁺ (0,2,3*(m'+1)+3,1,2) :=
    stepPlus_trans (step_stepPlus s1) (step_stepPlus s2)
  have hed : ((0,2,3*(m'+1)+3,1,2):Q) [fm]⊢* (0,2,3*m'+2,1,0) := by
    have h := edrain1 2 (3*m'+2)
    rwa [show (3*m'+2)+2*2 = 3*(m'+1)+3 from by ring] at h
  have hgrow : ((0,2,3*m'+2,1,0):Q) [fm]⊢* (0,3*m'+4,0,3*m'+3,0) :=
    grow (3*m'+4) (3*m'+3) (2*(3*m'+2)) 0 2 (3*m'+2) 1 (by omega) (by omega) (by omega) (by omega)
  have hbd := bdrain (3*m'+4) 0 (3*m'+3)
  rw [Nat.zero_add] at hbd
  have combined := stepStar_stepPlus_stepPlus hdrain
    (stepPlus_stepStar_stepPlus hturn (stepStar_trans hed (stepStar_trans hgrow hbd)))
  rw [show 3*(m'+1) = 3*m'+3 from by ring, show (3:ℕ)*m'+3+1 = 3*m'+4 from by ring]
  exact combined

theorem nonhalt : ¬halts fm c₀ := by
  refine stepStar_not_halts_not_halts (c₂ := ((0,0,0,3,5):Q)) ?_ ?_
  · execute fm 36
  · refine progress_nonhalt
      (P := fun q ↦ ∃ d e, q = ((0,0,0,d,e):Q) ∧ (e = d+1 ∨ e = d+2) ∧ 3 ≤ d) ?_ ?_
    · rintro q ⟨d, e, rfl, hge, hd⟩
      rcases Nat.even_or_odd' d with ⟨m, hm | hm⟩
      · subst hm
        rcases hge with he | he
        · subst he
          exact ⟨_, ⟨3*m+3, 3*m+5, rfl, Or.inr (by omega), by omega⟩, macro1 m⟩
        · subst he
          exact ⟨_, ⟨3*m+1, 3*m+3, rfl, Or.inr (by omega), by omega⟩, macro2 m⟩
      · subst hm
        rcases hge with he | he
        · subst he
          exact ⟨_, ⟨3*m+2, 3*m+3, rfl, Or.inl (by omega), by omega⟩, macro3 m⟩
        · subst he
          exact ⟨_, ⟨3*m, 3*m+1, rfl, Or.inl (by omega), by omega⟩, macro4 m (by omega)⟩
    · exact ⟨3, 5, rfl, Or.inr (by omega), by omega⟩

end Sz23_694_unofficial_150
