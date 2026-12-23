module

public import QXY.LocalMarks
public import QXY.SiteMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The frozen weight uses the unmarked clocks only at bonds with a blocked endpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough
variable {m n d : ℕ} (σ τ : State m n) (B : Finset (Site n)) (v : Tray n d) (r : Script n d)

theorem licence_strip (x : Site n) (a : Arc n) (ha : ¬Clear B a.1) :
    licence x (strip B r) a = licence x r a := by
  have he : groupSlots n d (strip B r) a.1 = groupSlots n d r a.1 := by
    simp [groupSlots,strip,ha]
  rw [licence,licence,bid,bid,he,show strip B r a = r a from ite_eq_right ha]

theorem quota_strip (x : Site n) (hx : x ∈ B) :
    quota σ τ x (pack v r) = quota σ τ x (pack v (strip B r)) := by
  rw [quota,quota,tone_pack,tone_pack,guard_pack v r (strip B r) σ τ]
  refine congrArg (_ * ·) (prod_congr rfl fun a _ => ?_)
  by_cases ha : hit x a
  · exact (licence_strip B r x a (clear_away hx ha)).symm
  simp [licence,ha]

theorem spoil_strip (x : Site n) (hx : x ∈ B) :
    spoil σ τ x (pack v r) = spoil σ τ x (pack v (strip B r)) := by
  have hh := strip_agree hx r
  simp only [spoil,base_pack v r (strip B r),quota_strip σ τ B v r x hx,
    spot_pack v _ _ hh,chosen_pack v r (strip B r),ready]

def live (x : Site n) (a : Arc n) :=
  if Clear B a.1 then licence x r a else 1

def remnant (x : Site n) :=
  if x ∈ B then spoil σ τ x (pack v r)
  else base σ τ x (pack v r) * (bit (guarded σ τ x (pack v r)) *
    ∏ a, if Clear B a.1 then 1 else licence x r a)

def frozen := ∏ x, remnant σ τ B v r x

theorem frozen_nn : 0 ≤ frozen σ τ B v r := by
  refine prod_nonneg fun x _ => ?_
  rw [remnant]
  split
  · exact spoil_nn ..
  refine mul_nonneg (base_nn ..) (mul_nonneg (bit_nn _) (prod_nonneg fun _ _ => ?_))
  split
  · exact zero_le_one
  exact licence_nn ..

theorem label_strip (x : Site n) :
    label σ τ B (pack v r) x =
      remnant σ τ B v (strip B r) x * ∏ a, live B r x a := by
  by_cases hx : x ∈ B
  · have he (a : Arc n) : live B r x a = 1 := by
      by_cases ha : hit x a
      · rw [live,ite_eq_right (clear_away hx ha)]
      simp [live,licence,ha]
    simp only [label,remnant,hx,ite_true,he,prod_const_one,mul_one]
    exact spoil_strip σ τ B v r x hx
  rw [label,remnant,ite_eq_right hx,ite_eq_right hx,ready,quota,tone_pack,
    base_pack v r (strip B r),guard_pack v r (strip B r) σ τ,mul_assoc,mul_assoc,← prod_mul_distrib]
  refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun a _ => ?_))
  rw [live]
  by_cases ha : Clear B a.1
  · rw [ite_eq_left ha,ite_eq_left ha,one_mul]
  rw [ite_eq_right ha,ite_eq_right ha,mul_one,licence_strip B r x a ha]

end QXY.Mark
