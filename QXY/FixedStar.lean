module

public import QXY.IncidentMask
public import QXY.FixProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Freeze every factor other than the clear pair offers, including the order check at a discarded site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} (σ τ : State m n) (B : Finset (Site n)) (v : Tray n d) (r : Script n d)

theorem grants_strip (x : Site n) (hx : x ∈ B) :
    grants σ τ x (pack v r) = grants σ τ x (pack v (strip B r)) := by
  rw [grants_pack,grants_pack,open_pack σ τ v r (strip B r)]
  refine congrArg (_ * ·) (prod_congr rfl fun a _ => ?_)
  by_cases he : x = src a
  · exact (issued_strip σ τ v r B x a (clear_away hx (Or.inl he))).symm
  simp [issued,he]

theorem discarded_strip (x : Site n) (hx : x ∈ B) :
    discarded σ τ x (pack v r) = discarded σ τ x (pack v (strip B r)) := by
  have hh := strip_agree hx r
  simp only [discarded,original,offered,grants_strip σ τ B v r x hx,
    spot_pack v _ _ hh,chosen_pack v r (strip B r)]

def live (x : Site n) (a : Arc n) :=
  if Clear B a.1 then issued σ τ v r x a else 1

def remnant (x : Site n) :=
  if x ∈ B then discarded σ τ x (pack v r)
  else bit (Interior σ τ x) * tagged σ τ x (chosen x (pack v r)) *
    (bit (openSite σ τ x (pack v r)) *
    ∏ a, if Clear B a.1 then 1 else issued σ τ v r x a)

def frozen := ∏ x, remnant σ τ B v r x

theorem frozen_nn : 0 ≤ frozen σ τ B v r := by
  refine prod_nonneg fun x _ => ?_
  rw [remnant]
  split
  · exact discarded_nn ..
  refine mul_nonneg (mul_nonneg (bit_nn _) (tagged_nn ..))
    (mul_nonneg (bit_nn _) (prod_nonneg fun _ _ => ?_))
  split
  · exact zero_le_one
  exact issued_nn ..

theorem label_strip (x : Site n) :
    label σ τ B (pack v r) x =
      remnant σ τ B v (strip B r) x * ∏ a, live σ τ B v r x a := by
  by_cases hx : x ∈ B
  · have he (a : Arc n) : live σ τ B v r x a = 1 := by
      by_cases ha : x = src a
      · rw [live,ite_eq_right (clear_away hx (Or.inl ha))]
      simp [live,issued,ha]
    simp only [label,remnant,hx,ite_true,he,prod_const_one,mul_one]
    exact discarded_strip σ τ B v r x hx
  rw [label,remnant,ite_eq_right hx,ite_eq_right hx,offered,grants_pack,
    chosen_pack v r (strip B r),open_pack σ τ v r (strip B r)]
  conv_rhs => rw [mul_assoc]; arg 2; rw [mul_assoc,← prod_mul_distrib]
  refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun a _ => ?_))
  rw [live]
  by_cases ha : Clear B a.1
  · rw [ite_eq_left ha,ite_eq_left ha,one_mul]
  rw [ite_eq_right ha,ite_eq_right ha,mul_one,issued_strip σ τ v r B x a ha]

end QXY.Weave
