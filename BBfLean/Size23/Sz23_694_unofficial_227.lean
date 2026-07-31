import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #227: [2/15, 99/14, 1375/2, 7/11, 9/7]

Vector representation:
```
 1 -1 -1  0  0
-1  2  0 -1  1
-1  0  3  0  1
 0  0  0  1 -1
 0  2  0 -1  0
```

This Fractran program doesn't halt.

The reachable orbit is an exponential doubling loop through canonical states
`(0,0,c,0,e)` with `e ≥ 1` and `c ≥ e`: one macro step deterministically maps
`(c,e) ↦ (c+e+3, 2e)`, so `e` doubles forever. Each macro decomposes as phase A
(move `e` into `d` via R4), then a phase-B drain: rounds `R1,R1,R2` shuttle `c`
and `d` while growing `a` and `e`, an `R2` drain finishes `d`, and an endgame of
`R3`/`R1` converts `a`,`b` back into `c` and `e`. The exact final values follow
from two invariants of the `d=0` endgame region: `3a+2b+c` (the final `c`) and
`a+b+e` (the final `e`). Non-halting is proved with `progress_nonhalt` over the
canonical family, which stays off the halting residue since `c ≥ e` is preserved.

Author: Claude (Opus 4.8)
Tokens used: 231612
-/

namespace Sz23_694_unofficial_227

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

-- Tuple equality from component equalities (keeps reshapes warning-free).
theorem qeq {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : ℕ}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (he : e1 = e2) :
    (⟨a1,b1,c1,d1,e1⟩ : Q) = ⟨a2,b2,c2,d2,e2⟩ := by
  subst ha; subst hb; subst hc; subst hd; subst he; rfl

-- Phase A: move all of e into d.
theorem phaseA : ∀ E C d, (⟨0,0,C,d,E⟩ : Q) [fm]⊢* ⟨0,0,C,d+E,0⟩ := by
  intro E
  induction' E with E ih <;> intro C d
  · simpa using (by finish : (⟨0,0,C,d,0⟩ : Q) [fm]⊢* ⟨0,0,C,d,0⟩)
  · step fm
    have := ih C (d+1)
    have h : (⟨0,0,C,(d+1)+E,0⟩ : Q) = ⟨0,0,C,d+(E+1),0⟩ := by
      exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h] at this
    exact this

-- Rounds: R1,R1,R2 repeated k times drains c by 2 and d by 1 per round, growing a and e.
theorem rounds : ∀ k a c d e, (⟨a,2,c+2*k,d+k,e⟩ : Q) [fm]⊢* ⟨a+k,2,c,d,e+k⟩ := by
  intro k
  induction' k with k ih <;> intro a c d e
  · simpa using (by finish : (⟨a,2,c,d,e⟩ : Q) [fm]⊢* ⟨a,2,c,d,e⟩)
  · have h1 : (⟨a,2,c+2*(k+1),d+(k+1),e⟩ : Q) = ⟨a,2,(c+2*k)+2,(d+k)+1,e⟩ := by
      exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h1]
    step fm
    step fm
    step fm
    have := ih (a+1) c d (e+1)
    have h2 : (⟨(a+1)+k,2,c,d,(e+1)+k⟩ : Q) = ⟨a+(k+1),2,c,d,e+(k+1)⟩ := by
      exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h2] at this
    exact this

-- R2 drain (with c = 0): drains d fully into b and e.
theorem r2drain : ∀ k a b e, (⟨a+k,b,0,k,e⟩ : Q) [fm]⊢* ⟨a,b+2*k,0,0,e+k⟩ := by
  intro k
  induction' k with k ih <;> intro a b e
  · simpa using (by finish : (⟨a,b,0,0,e⟩ : Q) [fm]⊢* ⟨a,b,0,0,e⟩)
  · have h1 : (⟨a+(k+1),b,0,k+1,e⟩ : Q) = ⟨(a+k)+1,b,0,k+1,e⟩ := by
      exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h1]
    step fm
    have := ih a (b+2) (e+1)
    have h2 : (⟨a,(b+2)+2*k,0,0,(e+1)+k⟩ : Q) = ⟨a,b+2*(k+1),0,0,e+(k+1)⟩ := by
      exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h2] at this
    exact this

-- Endgame drain (d = 0): converts all of a,b into c and e.
-- Uses conserved quantities φ = 3a+2b+c (final c) and a+b+e (final e).
theorem endDrain : ∀ n a b c e, a + 2*b = n → (1 ≤ a ∨ (1 ≤ b ∧ 1 ≤ c)) →
    (⟨a,b,c,0,e⟩ : Q) [fm]⊢* ⟨0,0,3*a+2*b+c,0,a+b+e⟩ := by
  intro n
  induction' n using Nat.strongRecOn with n IH
  intro a b c e hn hP
  by_cases hbc : 1 ≤ b ∧ 1 ≤ c
  · obtain ⟨hb, hc⟩ := hbc
    obtain ⟨b, rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
    step fm
    have := IH ((a+1)+2*b) (by omega) (a+1) b c e rfl (Or.inl (by omega))
    have heq : (⟨0,0,3*a+2*(b+1)+(c+1),0,a+(b+1)+e⟩ : Q)
             = ⟨0,0,3*(a+1)+2*b+c,0,(a+1)+b+e⟩ := by
      exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [heq]; exact this
  · have ha : 1 ≤ a := by
      rcases hP with h | h
      · exact h
      · exact absurd h hbc
    obtain ⟨a, rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
    by_cases hc : c = 0
    · subst hc
      step fm
      by_cases hab : a = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := hab
        have heq : (⟨0,0,3*(0+1)+2*0+0,0,(0+1)+0+e⟩ : Q) = ⟨0,0,3,0,e+1⟩ := by
          exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [heq]; finish
      · have := IH (a+2*b) (by omega) a b 3 (e+1) rfl
          (by rcases Nat.eq_zero_or_pos a with h | h
              · exact Or.inr ⟨by omega, by omega⟩
              · exact Or.inl (by omega))
        have heq : (⟨0,0,3*(a+1)+2*b+0,0,(a+1)+b+e⟩ : Q)
                 = ⟨0,0,3*a+2*b+3,0,a+b+(e+1)⟩ := by
          exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [heq]; exact this
    · have hb : b = 0 := by
        by_contra h; exact hbc ⟨by omega, by omega⟩
      subst hb
      step fm
      by_cases ha0 : a = 0
      · subst ha0
        have heq : (⟨0,0,3*(0+1)+2*0+c,0,(0+1)+0+e⟩ : Q) = ⟨0,0,c+3,0,e+1⟩ := by
          exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [heq]; finish
      · have := IH (a+2*0) (by omega) a 0 (c+3) (e+1) rfl (Or.inl (by omega))
        have heq : (⟨0,0,3*(a+1)+2*0+c,0,(a+1)+0+e⟩ : Q)
                 = ⟨0,0,3*a+2*0+(c+3),0,a+0+(e+1)⟩ := by
          exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [heq]; exact this

-- Phase B: from (0,0,C,D,0) reach the next canonical state (0,0,C+D+3,0,2D).
theorem phaseB : ∀ C D, 1 ≤ D → D ≤ C →
    (⟨0,0,C,D,0⟩ : Q) [fm]⊢* ⟨0,0,C+D+3,0,2*D⟩ := by
  intro C D hD hDC
  obtain ⟨D, rfl⟩ : ∃ D', D = D'+1 := ⟨D-1, by omega⟩
  step fm  -- R5: (0,0,C,D+1,0) → (0,2,C,D,0)
  by_cases hreg : 2*D ≤ C
  · -- Regime 2: rounds drain d fully.
    obtain ⟨c', rfl⟩ : ∃ c', C = 2*D + c' := ⟨C - 2*D, by omega⟩
    have hr := rounds D 0 c' 0 0
    have hL : (⟨0,2,2*D+c',D,0⟩ : Q) = ⟨0,2,c'+2*D,0+D,0⟩ := by
      exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hL]
    refine stepStar_trans hr ?_
    have he := endDrain (D + 2*2) D 2 c' D rfl
      (by rcases Nat.eq_zero_or_pos D with h | h
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl (by omega))
    have hM : (⟨0+D,2,c',0,0+D⟩ : Q) = ⟨D,2,c',0,D⟩ := by
      exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
    have hT : (⟨0,0,3*D+2*2+c',0,D+2+D⟩ : Q)
            = ⟨0,0,(2*D+c')+(D+1)+3,0,2*(D+1)⟩ := by
      exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hM, ← hT]; exact he
  · -- Regime 1: c drains to 0 or 1 first.
    obtain ⟨K, hK | hK⟩ := Nat.even_or_odd' C
    · -- C = 2*K (even)
      subst hK
      have hr := rounds K 0 0 (D-K) 0
      have hL : (⟨0,2,2*K,D,0⟩ : Q) = ⟨0,2,0+2*K,(D-K)+K,0⟩ := by
        exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hL]
      refine stepStar_trans hr ?_
      have hd := r2drain (D-K) (2*K-D) 2 K
      have hM : (⟨0+K,2,0,D-K,0+K⟩ : Q) = ⟨(2*K-D)+(D-K),2,0,D-K,K⟩ := by
        exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hM]
      refine stepStar_trans hd ?_
      have he := endDrain ((2*K-D) + 2*(2+2*(D-K))) (2*K-D) (2+2*(D-K)) 0 D rfl
        (Or.inl (by omega))
      have hM2 : (⟨2*K-D,2+2*(D-K),0,0,K+(D-K)⟩ : Q)
               = ⟨2*K-D,2+2*(D-K),0,0,D⟩ := by
        exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
      have hT : (⟨0,0,3*(2*K-D)+2*(2+2*(D-K))+0,0,(2*K-D)+(2+2*(D-K))+D⟩ : Q)
              = ⟨0,0,2*K+(D+1)+3,0,2*(D+1)⟩ := by
        exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hM2, ← hT]; exact he
    · -- C = 2*K+1 (odd)
      subst hK
      have hr := rounds K 0 1 (D-K) 0
      have hL : (⟨0,2,2*K+1,D,0⟩ : Q) = ⟨0,2,1+2*K,(D-K)+K,0⟩ := by
        exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hL]
      refine stepStar_trans hr ?_
      have hM : (⟨0+K,2,1,D-K,0+K⟩ : Q) = ⟨K,2,1,D-K,K⟩ := by
        exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hM]
      step fm  -- R1: (K,2,1,D-K,K) → (K+1,1,0,D-K,K)
      have hd := r2drain (D-K) (2*K+1-D) 1 K
      have hM2 : (⟨K+1,1,0,D-K,K⟩ : Q) = ⟨(2*K+1-D)+(D-K),1,0,D-K,K⟩ := by
        exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hM2]
      refine stepStar_trans hd ?_
      have he := endDrain ((2*K+1-D) + 2*(1+2*(D-K))) (2*K+1-D) (1+2*(D-K)) 0 D rfl
        (Or.inl (by omega))
      have hM3 : (⟨2*K+1-D,1+2*(D-K),0,0,K+(D-K)⟩ : Q)
               = ⟨2*K+1-D,1+2*(D-K),0,0,D⟩ := by
        exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
      have hT : (⟨0,0,3*(2*K+1-D)+2*(1+2*(D-K))+0,0,(2*K+1-D)+(1+2*(D-K))+D⟩ : Q)
              = ⟨0,0,(2*K+1)+(D+1)+3,0,2*(D+1)⟩ := by
        exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hM3, ← hT]; exact he

-- Full canonical macro: doubles e and grows c by e+3.
theorem macroStep : ∀ c e, 1 ≤ e → e ≤ c →
    (⟨0,0,c,0,e⟩ : Q) [fm]⊢⁺ ⟨0,0,c+e+3,0,2*e⟩ := by
  intro c e he hce
  have ha := phaseA e c 0
  have hA : (⟨0,0,c,0+e,0⟩ : Q) = ⟨0,0,c,e,0⟩ := by
    exact qeq (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hA] at ha
  have hb := phaseB c e he hce
  refine stepStar_stepPlus (stepStar_trans ha hb) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

theorem nonhalt : ¬halts fm c₀ := by
  refine stepStar_not_halts_not_halts (c₂ := ⟨0,0,3,0,1⟩) (by execute fm 1) ?_
  refine progress_nonhalt (fun q ↦ ∃ c e, q = ⟨0,0,c,0,e⟩ ∧ 1 ≤ e ∧ e ≤ c) ?_ ?_
  · intro q hq
    obtain ⟨c, e, rfl, he, hce⟩ := hq
    exact ⟨⟨0,0,c+e+3,0,2*e⟩, ⟨c+e+3, 2*e, rfl, by omega, by omega⟩, macroStep c e he hce⟩
  · exact ⟨3, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_227
