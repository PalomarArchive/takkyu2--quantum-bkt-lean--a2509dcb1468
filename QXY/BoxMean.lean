module

public import QXY.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four-corner averaging bounds the gradient energy by half the sum on the two diagonals. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

def corner (f : Plane → ℝ) (x : Plane) :=
  (f x + f (x-unitH) + f (x-unitV) + f (x-unitH-unitV))/4

def gradH (f : Plane → ℝ) (x : Plane) :=
  (f x + f (x-unitH) - f (x-unitV) - f (x-unitH-unitV))/2

def gradV (f : Plane → ℝ) (x : Plane) :=
  (f (x-unitH) + f (x-unitH-unitV) - f x - f (x-unitV))/2

variable {n : ℕ} {f : Plane → ℝ}

theorem contact (f : Plane → ℝ) (x : Site n) :
    curl n (corner f) (x,false) = (gradH f (pick x) + gradH f (pick x-unitV))/2 ∧
    curl n (corner f) (x,true) = (gradV f (pick x) + gradV f (pick x-unitH))/2 := by
  simp only [curl_at,left,right,ite_true,Bool.false_eq_true,ite_false,corner,gradH,gradV]
  rw [sub_right_comm (pick x) unitV unitH]
  constructor <;> ring

theorem across_avg (f : Plane → ℝ) (x : Plane) :
    (gradH f x)^2 + (gradV f x)^2 =
    ((f x - f (x-unitH-unitV))^2 + (f (x-unitH) - f (x-unitV))^2)/2 := by
  unfold gradH gradV
  ring

theorem shift_energy (g : Plane → ℝ) (h : ∀ x y, project n x = project n y → g x = g y)
    (v : Plane) :
    (∑ x : Site n, ((g (pick x) + g (pick x-v))/2)^2) ≤ ∑ x : Site n, g (pick x)^2 := by
  have he (x : Site n) : g (pick (x-project n v)) = g (pick x-v) :=
    h _ _ (by rw [project_pick,map_sub,project_pick])
  have hm := Equiv.sum_comp (Equiv.subRight (project n v)) (fun x => g (pick x)^2)
  change ∑ x : Site n, g (pick (x-project n v))^2 = _ at hm
  simp only [he] at hm
  calc
    _ ≤ ∑ x : Site n, (g (pick x)^2 + g (pick x-v)^2)/2 := by
      refine sum_le_sum fun x _ => ?_
      nlinarith [sq_nonneg (g (pick x)-g (pick x-v))]
    _ = _ := by rw [← Finset.sum_div,sum_add_distrib,hm]; ring

theorem corner_energy (h : Lifted n 0 f) :
    energy (curl n (corner f)) ≤
      ((∑ x : Site n, (f (pick x) - f (pick x-unitH-unitV))^2) +
       (∑ x : Site n, (f (pick x-unitH) - f (pick x-unitV))^2))/2 := by
  have hp {x y : Plane} (he : project n x = project n y) : f x = f y := by
    simpa using lifted_equal h he
  have hh : ∀ x y, project n x = project n y → gradH f x = gradH f y := by
    intro x y he
    unfold gradH
    rw [hp he,hp (show project n (x-unitH) = project n (y-unitH) by rw [map_sub,map_sub,he]),
      hp (show project n (x-unitV) = project n (y-unitV) by rw [map_sub,map_sub,he]),
      hp (show project n (x-unitH-unitV) = project n (y-unitH-unitV) by simp [he])]
  have hv : ∀ x y, project n x = project n y → gradV f x = gradV f y := by
    intro x y he
    unfold gradV
    rw [hp he,hp (show project n (x-unitH) = project n (y-unitH) by rw [map_sub,map_sub,he]),
      hp (show project n (x-unitV) = project n (y-unitV) by rw [map_sub,map_sub,he]),
      hp (show project n (x-unitH-unitV) = project n (y-unitH-unitV) by simp [he])]
  rw [energy,Fintype.sum_prod_type_right,Fintype.sum_bool,add_comm]
  simp only [(contact _ _).1,(contact _ _).2]
  refine (add_le_add (shift_energy _ hh unitV) (shift_energy _ hv unitH)).trans_eq ?_
  rw [← sum_add_distrib]
  simp only [across_avg,← Finset.sum_div,sum_add_distrib]

end QXY.Rough
