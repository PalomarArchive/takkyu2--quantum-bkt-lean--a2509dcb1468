module

public import QXY.ColumnTwist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average squared row sums are at most one third, also after twisting a column. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

def triAvg (S : Finset I) (w : I → ℝ) (f : I → I → I → ℝ) :=
  avg S w fun i => avg S w fun j => avg S w fun k => f i j k

theorem tri_flip (S : Finset I) (w : I → ℝ) (f : I → I → I → ℝ) :
    triAvg S w (fun i j k => f j i k) = triAvg S w f := avg_comm ..

theorem tri_middle (S : Finset I) (w : I → ℝ) (f : I → I → I → ℝ) :
    triAvg S w (fun i j k => f i k j) = triAvg S w f :=
  avg_congr fun _ _ => avg_comm ..

theorem Pattern.third (h : Pattern S b e) (p : ChanceVec S w) (hf : ∀ i ∈ S, |f i| ≤ 1) :
    avg S w (fun j => dot S w f (b j)^2) ≤ 1/3 := by
  let t (i j k) := f j*b i j*(f k*b i k)
  have ha : triAvg S w (fun i j k => t i j k + t j i k + t k i j) ≤ 1 :=
    p.upper fun i hi => p.upper fun j hj => p.upper fun k hk => h.twist hf hi hj hk
  have hb : triAvg S w t = avg S w fun j => dot S w f (b j)^2 := by
    unfold triAvg t dot
    simp only [avg_mul,avg_right,sq]
  have hc : triAvg S w (fun i j k => t k i j) = triAvg S w t :=
    (tri_middle S w (fun i j k => t j i k)).trans (tri_flip ..)
  have hd : triAvg S w (fun i j k => t j i k) = triAvg S w t := tri_flip ..
  unfold triAvg at *
  simp only [avg_add] at ha
  linarith only [hb,hc,hd,ha]

theorem Pattern.row_third (h : Pattern S b e) (p : ChanceVec S w) :
    avg S w (fun j => (avg S w (b j))^2) ≤ 1/3 := by
  simpa only [dot,one_mul] using h.third p (f:=fun _ => 1) (by simp)

theorem square_absorb (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hm : 2 ≤ m) : |x*y^m| ≤ y^2 := by
  rw [abs_mul,abs_pow,← sq_abs]
  exact (mul_le_of_le_one_left (by positivity) hx).trans
    (pow_le_pow_of_le_one (abs_nonneg _) hy hm)

theorem Pattern.coupling (h : Pattern S b e) (p : ChanceVec S w)
    (hi : i ∈ S) (hd : ∀ j ∈ S, |d j| ≤ 1) (hm : 2 ≤ m) :
    avg S w (fun j => b i j*d j*dot S w (b i) (b j)^m) ≤ 1/3 := by
  refine le_trans (p.mono fun j hj => ?_) (h.third p (h.bounded i hi))
  exact (le_abs_self _).trans (square_absorb (unit_prod (h.bounded _ hi _ hj) (hd j hj))
    (h.product_abs p hi hj) hm)

end QXY.Cascade
