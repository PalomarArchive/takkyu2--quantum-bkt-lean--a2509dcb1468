module

public import QXY.QuadraticSide
public import QXY.TileRules
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quadratic height profiles with a separate additive constant on each square. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y : Plane} {z a b L : ℝ} {i j : ℕ} {v : ℕ → ℝ}

def ord (x : Plane) := min x.1.natAbs x.2.natAbs

def credit (v : ℕ → ℝ) (m : ℕ) := spacing m + 2/3*m*v m

def heightAt (r h : ℕ) (v : ℕ → ℝ) (m : ℕ) (t : ℝ) :=
  (∑ j ∈ Ico r (min m h), credit v j) +
    v m * (t^2 - (m:ℝ)*(m-1:ℝ)/3)

def contour (r h : ℕ) (v : ℕ → ℝ) (x : Plane) :=
  heightAt r h v (lev x) (ord x)

def spanSum (r h : ℕ) (v : ℕ → ℝ) := ∑ j ∈ Ico r h, credit v j

structure Profile (r h : ℕ) (v : ℕ → ℝ) : Prop where
  valid : 1 ≤ r
  room : r < h
  simple : ∀ j, Ratio (v j)
  inner : ∀ j, j ≤ r → v j = 0
  outer : ∀ j, h ≤ j → v j = 0
  nonneg : ∀ j, 0 ≤ v j

theorem ord_le (x : Plane) : ord x ≤ lev x := by rw [ord,lev_eq]; omega

theorem ord_lip (h : sep x y ≤ 1) : ord x ≤ ord y + 1 := by
  unfold sep at h
  unfold ord
  omega

theorem lev_lip (h : sep x y ≤ 1) : lev x ≤ lev y + 1 := by
  unfold lev
  have := sep_tri x y 0
  omega

theorem Profile.zero (hv : Profile r h v) (hx : lev x ≤ r) : contour r h v x = 0 := by
  simp [contour,heightAt,hv.inner _ hx,Ico_eq_empty_of_le ((min_le_left (lev x) h).trans hx)]

theorem Profile.full (hv : Profile r h v) (hx : h ≤ lev x) :
    contour r h v x = spanSum r h v := by
  simp [contour,heightAt,hv.outer _ hx,spanSum,min_eq_right hx]

theorem Profile.cost_pos (hv : Profile r h v) (m : ℕ) : 0 < credit v m := by
  have := hv.nonneg m
  unfold credit spacing
  positivity

theorem Profile.pos (hv : Profile r h v) : 0 < spanSum r h v :=
  sum_pos (fun i _ => hv.cost_pos i) (nonempty_Ico.mpr hv.room)

theorem Profile.credit_rat (hv : Profile r h v) (m : ℕ) : Ratio (credit v m) := by
  have ha := ration_nat m
  exact (ration_one.div (ha.add ⟨1/2,by norm_num⟩)).add
    (((show Ratio (2/3) from ⟨2/3,by norm_num⟩).mul ha).mul (hv.simple _))

theorem Profile.rat (hv : Profile r h v) (x : Plane) : Ratio (contour r h v x) := by
  have ha := ration_nat (lev x)
  have ht := ration_nat (ord x)
  unfold contour heightAt
  rw [sq]
  exact (ration_total (fun m _ => hv.credit_rat m)).add ((hv.simple _).mul
    ((ht.mul ht).sub ((ha.mul (ha.sub ration_one)).div ⟨3,by norm_num⟩)))

theorem height_diff (hr : r ≤ m) (hh : m < h) (t : ℝ) :
    heightAt r h v (m+1) t - heightAt r h v m t =
    spacing m + (v (m+1) - v m)*(t^2-mean2 m) := by
  rw [heightAt,heightAt,min_eq_left hh,min_eq_left hh.le,sum_Ico_succ_top hr,credit,mean2]
  push_cast
  ring

theorem height_spin (a : Face) {t : ℤ} (ht : t.natAbs ≤ m) :
    contour r h v (spinPoint a m t) = heightAt r h v m t := by
  have hx : lev (spinPoint a m t) = m ∧ ord (spinPoint a m t) = t.natAbs := by
    rcases a with ⟨_|_,_|_⟩ <;> simp [spinPoint,lev_eq,ord] <;> omega
  rw [contour,hx.1,hx.2,heightAt,heightAt]
  have ha : (t.natAbs:ℝ)^2 = (t:ℝ)^2 := by simp
  rw [ha]

end QXY.Rings
