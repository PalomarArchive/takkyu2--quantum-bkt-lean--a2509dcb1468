module

public import QXY.ContourCost
public import QXY.ProbeTile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound all axial and diagonal increments before pasting a profile. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y : Plane} {z a b L : ℝ} {i j : ℕ} {v : ℕ → ℝ}

def excursion (m : ℕ) := max (mean2 m) ((m:ℝ)^2 - mean2 m)
def charge (v : ℕ → ℝ) (m : ℕ) :=
  spacing m + |v (m+1) - v m| * excursion m + (2*m+1:ℝ)*v (m+1)

def Smooth (r h : ℕ) (v : ℕ → ℝ) (L : ℝ) :=
  ∀ m, r ≤ m → m < h → charge v m ≤ L

theorem excursion_nn (m : ℕ) : 0 ≤ excursion m :=
  (show 0 ≤ mean2 m by unfold mean2; positivity).trans (le_max_left ..)

theorem close_sq (hi : i ≤ m+1) (hj : j ≤ m) (h₁ : i ≤ j+1) (h₂ : j ≤ i+1) :
    |(i:ℝ)^2 - (j:ℝ)^2| ≤ 2*m+1 := by
  have hx : (i:ℝ) ≤ m+1 := by exact_mod_cast hi
  have hy : (j:ℝ) ≤ m := by exact_mod_cast hj
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ i+j by positivity)]
  have ht : |(i:ℝ)-j| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [show (i:ℝ) ≤ j+1 by exact_mod_cast h₁,show (j:ℝ) ≤ i+1 by exact_mod_cast h₂]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (by linarith)

theorem height_change (hv : Profile r h v) (hs : Smooth r h v L)
    (hr : r ≤ m) (hh : m < h)
    (hi : i ≤ m+1) (hj : j ≤ m) (h₁ : i ≤ j+1) (h₂ : j ≤ i+1) :
    |heightAt r h v (m+1) i - heightAt r h v m j| ≤ L := by
  have ht : |(j:ℝ)^2-mean2 m| ≤ excursion m := by
    rw [abs_le]
    exact ⟨by linarith [sq_nonneg (j:ℝ),show mean2 m ≤ excursion m from le_max_left ..],
      le_trans (b:=(m:ℝ)^2-mean2 m) (by gcongr) (le_max_right ..)⟩
  have h₃ : heightAt r h v (m+1) i - heightAt r h v m j =
      (heightAt r h v (m+1) j - heightAt r h v m j) + ((i:ℝ)^2 - (j:ℝ)^2)*v (m+1) := by
    unfold heightAt
    ring
  rw [h₃,height_diff hr hh]
  refine (abs_add_le ..).trans (le_trans (add_le_add (abs_add_le ..) (le_refl _)) ?_)
  rw [abs_of_pos (show 0 < spacing m by unfold spacing; positivity),abs_mul,abs_mul,
    abs_of_nonneg (hv.nonneg _)]
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (abs_nonneg _)))
    (mul_le_mul_of_nonneg_right (close_sq hi hj h₁ h₂) (hv.nonneg _))).trans (hs m hr hh)

theorem Smooth.side (hs : Smooth r h v L) (hv : Profile r h v)
    (hr : r < m) (hh : m ≤ h)
    (hi : i ≤ m) (hj : j ≤ m) (h₁ : i ≤ j+1) (h₂ : j ≤ i+1) :
    |heightAt r h v m i - heightAt r h v m j| ≤ L := by
  cases m with
  | zero => omega
  | succ m =>
    have ha : |(i:ℝ)^2 - (j:ℝ)^2| ≤ 2*m+1 := by
      rcases hj.eq_or_lt with he|he
      · rcases hi.eq_or_lt with hd|hd
        · rw [hd,he,sub_self,abs_zero]; positivity
        rw [abs_sub_comm]
        exact close_sq hj (by omega) h₂ h₁
      exact close_sq hi (by omega) h₁ h₂
    have he (s : ℝ) : heightAt r h v (m+1) s - heightAt r h v (m+1) j =
        (s^2-(j:ℝ)^2)*v (m+1) := by unfold heightAt; ring
    rw [he,abs_mul,abs_of_nonneg (hv.nonneg _)]
    refine (mul_le_mul_of_nonneg_right ha (hv.nonneg _)).trans ((le_add_of_nonneg_left ?_).trans
      (hs m (by omega) hh))
    exact add_nonneg (by unfold spacing; positivity) (mul_nonneg (abs_nonneg _) (excursion_nn _))

end QXY.Rings
