import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #235: [25/18, 22/35, 1029/2, 3/11, 5/7]

Vector representation:
```
-1 -2  2  0  0
 1  0 -1 -1  1
-1  1  0  3  0
 0  1  0  0 -1
 0  0  1 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11`. This machine is a
register relabelling of the already-proven holdout #188 (`a↦a, b↦c, c↦d, d↦e, e↦b`),
but the deterministic priority of the two "5^2" / "22/35" rules is swapped, so the
micro-orbits differ and the drain must be rebuilt for #235's own rule order.

From `c₀` the orbit settles (after one step) into the canonical family `(0,B,0,D,0)`
(only `b` and `d` nonzero). The reachable `B` is always odd, so writing `B = 2m+1` and
`D = m+G+2` one macro-round maps `(m,G) ↦ (2m+1, m+G)`, i.e. `B ↦ 2B+1` and `D ↦ D+B`:
both registers grow without bound.

Each round opens with `R5,R2` (`(0,B,0,D,0) ⊢⁺ (1,B,0,D-2,1)`), then runs a single
interleaved drain in which `R1` (`a-1,b-2,c+2`), `R2` (`a+1,c-1,d-1,e+1`) and `R3`
(`a-1,b+1,d+3`) fire by #235's priority, consuming `a`/`b` and rebuilding via `c`/`d`.
This whole drain is captured by one strong-induction lemma `GDRAIN`, which from a fuelled
state (`a+d ≥ b/2+1`, `1 ≤ a+c`, and a recovery condition when `b=0`) reaches
`(0,2,0, 4a+3c+d+b-2, e+2a+3c+2b-4)`, decreasing the measure `9a+5b+9c+d` at every step.
Applied to the post-opener state `(1,B,0,D-2,1)` it yields `(0,2,0,D+B,2B-1)`, whose `e`
register is then drained into `b` by `R4` to reach the next canonical `(0,2B+1,0,D+B,0)`.
The precondition reduces to `D ≥ m+1`, preserved by the macro, so
`progress_nonhalt_simple` closes the goal.

Author: Claude Code (Opus 4.8)
Tokens used: 129551
-/

namespace Sz23_694_unofficial_235

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+3, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Opener: `R5` then `R2` seed the interleaved drain. -/
theorem opener (B D : ℕ) : (⟨0,B,0,D+2,0⟩:Q) [fm]⊢⁺ ⟨1,B,0,D,1⟩ := by
  step fm
  step fm
  finish

/-- Final descent: register `e` drains into `b` (rule `R4`). -/
theorem descent : ∀ E B D, (⟨0,B,0,D,E⟩:Q) [fm]⊢* ⟨0,B+E,0,D,0⟩ := by
  intro E; induction E with
  | zero => intro B D; finish
  | succ E ih =>
    intro B D
    step fm
    rw [show B+(E+1) = (B+1)+E from by ring]
    exact ih (B+1) D

/-- The interleaved drain, respecting #235's rule priority. From any fuelled state
(`a+d ≥ ⌊b/2⌋+1`, `1 ≤ a+c`, and `b = 0 → 2 ≤ a+c`) the machine reaches `(0,2,0,c',d')`
where `c'+2 = 4a+3c+d+b` and `d'+4 = e+2a+3c+2b`. Proved by induction on a bound `N` on
the strictly decreasing measure `9a+5b+9c+d`. -/
theorem GDRAIN : ∀ N a b c d e c' d',
    9*a+5*b+9*c+d ≤ N →
    a + d ≥ b/2 + 1 →
    1 ≤ a + c →
    (b = 0 → 2 ≤ a + c) →
    c' + 2 = 4*a+3*c+d+b →
    d' + 4 = e+2*a+3*c+2*b →
    (⟨a,b,c,d,e⟩:Q) [fm]⊢* ⟨0,2,0,c',d'⟩ := by
  intro N
  induction N with
  | zero => intro a b c d e c' d' hN hF1 hF2 hF3 hc hd; exfalso; omega
  | succ N ih =>
    intro a b c d e c' d' hN hF1 hF2 hF3 hc hd
    rcases a with _ | a
    · -- a = 0
      rcases c with _ | c
      · exfalso; omega
      · rcases d with _ | d
        · exfalso; omega
        · -- R2 : (0,b,c+1,d+1,e) → (1,b,c,d,e+1)
          step fm
          apply stepStar_trans (ih 1 b c d (e+1) c' d' (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega))
          finish
    · -- a = a+1
      rcases b with _ | _ | b
      · -- b = 0
        rcases c with _ | c
        · -- b=0, c=0 : R3
          have hA := hF3 rfl
          step fm
          apply stepStar_trans (ih a 1 0 (d+3) e c' d' (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega))
          finish
        · rcases d with _ | d
          · -- b=0, c=c+1, d=0 : R3
            step fm
            apply stepStar_trans (ih a 1 (c+1) 3 e c' d' (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega))
            finish
          · -- b=0, c=c+1, d=d+1 : R2
            step fm
            apply stepStar_trans (ih (a+2) 0 c d (e+1) c' d' (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega))
            finish
      · -- b = 1
        rcases c with _ | c
        · -- b=1, c=0 : R3
          rcases a with _ | a
          · -- a=0 (so a-reg = 1) : R3 lands on target
            step fm
            rw [show c' = d+3 from by omega, show d' = e from by omega]
            finish
          · -- a = a+1 : R3
            step fm
            apply stepStar_trans (ih (a+1) 2 0 (d+3) e c' d' (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega))
            finish
        · rcases d with _ | d
          · -- b=1, c=c+1, d=0 : R3
            step fm
            apply stepStar_trans (ih a 2 (c+1) 3 e c' d' (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega))
            finish
          · -- b=1, c=c+1, d=d+1 : R2
            step fm
            apply stepStar_trans (ih (a+2) 1 c d (e+1) c' d' (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega))
            finish
      · -- b = b+2 : R1
        step fm
        apply stepStar_trans (ih a b (c+2) d e c' d' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega))
        finish

/-- Canonical → canonical macro `(m,G) ↦ (2m+1, m+G)`. -/
theorem cycle (m G : ℕ) :
    (⟨0,2*m+1,0,m+G+2,0⟩:Q) [fm]⊢⁺ ⟨0,4*m+3,0,3*m+G+3,0⟩ := by
  have hop : (⟨0,2*m+1,0,m+G+2,0⟩:Q) [fm]⊢⁺ ⟨1,2*m+1,0,m+G,1⟩ := opener (2*m+1) (m+G)
  have hdr : (⟨1,2*m+1,0,m+G,1⟩:Q) [fm]⊢* ⟨0,2,0,3*m+G+3,4*m+1⟩ :=
    GDRAIN (9*1+5*(2*m+1)+9*0+(m+G)) 1 (2*m+1) 0 (m+G) 1 (3*m+G+3) (4*m+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hde : (⟨0,2,0,3*m+G+3,4*m+1⟩:Q) [fm]⊢* ⟨0,4*m+3,0,3*m+G+3,0⟩ := by
    have h := descent (4*m+1) 2 (3*m+G+3)
    rwa [show 2+(4*m+1) = 4*m+3 from by ring] at h
  exact stepPlus_stepStar_stepPlus hop (stepStar_trans hdr hde)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,1,0,3,0⟩:Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨0, 2*p.1+1, 0, p.1+p.2+2, 0⟩ : Q)) (0, 1)
  intro i
  obtain ⟨m, G⟩ := i
  refine ⟨(2*m+1, m+G), ?_⟩
  show (⟨0,2*m+1,0,m+G+2,0⟩:Q) [fm]⊢⁺ ⟨0,2*(2*m+1)+1,0,(2*m+1)+(m+G)+2,0⟩
  rw [show 2*(2*m+1)+1 = 4*m+3 from by ring, show (2*m+1)+(m+G)+2 = 3*m+G+3 from by ring]
  exact cycle m G

end Sz23_694_unofficial_235
