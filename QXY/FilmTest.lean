module

public import QXY.FilmChord
public import QXY.FilmList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two tests per interval suffice for comparison of weighted Gaussian sums. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
variable {A B : List Dot} {o : Dot} {f g : Dot → ℝ}

def canvas (A : List Dot) (f : Dot → ℝ) (x : ℝ) :=
  collect A (fun o => f o * o.light x)

theorem canvas_chord (ha : Good A) (hf : ∀ o, 0 ≤ f o) (m : ℝ) (hv : |v| ≤ 1) :
    canvas A f (m+v/16) ≤
      401/400*(left v * canvas A f (m-1/16)+right v * canvas A f (m+1/16)) := by
  unfold canvas collect
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (Dot.chord _ (ha.index i) m hv) (hf (A.get i))]

theorem canvas_twin (ha : Good A) (hf : ∀ o, 0 ≤ f o) (m : ℝ) (hv : |v| ≤ 1) :
    2*(399/400)*canvas A f m ≤ canvas A f (m+v/16)+canvas A f (m+(-v)/16) := by
  unfold canvas collect
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (Dot.twin_chord _ (ha.index i) m hv) (hf (A.get i))]

def Pass (A : List Dot) (f g : Dot → ℝ) (m : ℝ) :=
  401*(canvas A f (m-1/16)+canvas A g (m+1/16)) ≤ 798*canvas A g m ∧
  401*(canvas A f (m+1/16)+canvas A g (m-1/16)) ≤ 798*canvas A g m

theorem Pass.inside (ha : Good A) (hf : ∀ o, 0 ≤ f o) (hg : ∀ o, 0 ≤ g o)
    (hx : Pass A f g x) (hv : |v| ≤ 1) :
    canvas A f (x+v/16) ≤ canvas A g (x+v/16) := by
  have h₁ := canvas_chord ha hf x hv
  have h₂ := canvas_chord ha hg x (show |-v| ≤ 1 by rwa [abs_neg])
  have h₃ := canvas_twin ha hg x hv
  have hh := abs_le.mp hv
  have h₄ := mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ left v by unfold left; linarith)
  have h₅ := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ right v by unfold right; linarith)
  simp only [left,right] at h₁ h₂ h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

end QXY.Mosaic
