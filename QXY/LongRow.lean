module

public import QXY.Fan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An integer source path with a periodic correction of logarithmic energy. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n d : ℕ}

def unitAt (p : Site n) (x : Site n) := bit (x = p)

def row (n d : ℕ) : Stream n := fun e =>
  if e.2 then 0 else bit (e.1.1.val < d ∧ e.1.2 = 0)

theorem row_integer (n d : ℕ) : IntegerFlow (row n d) := by
  intro e
  unfold row bit
  split_ifs
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  exact ⟨0,by simp⟩

theorem row_source (z : Coord n) (x : Site n) :
    source x (row n z.val) = unitAt 0 x - unitAt (z,0) x := by
  rcases x with ⟨a,b⟩
  have hz := z.val_lt
  have hh := wrap a
  have ha := a.val_lt
  simp only [source,LinearMap.coe_mk,AddHom.coe_mk,row,step,ite_true,Bool.false_eq_true,ite_false,
    Prod.fst_sub,Prod.snd_sub,sub_zero,add_zero,unitAt,Prod.mk.injEq,Prod.mk_eq_zero,
    ← ZMod.val_eq_zero,show a = z ↔ a.val = z.val from (ZMod.val_injective _).eq_iff.symm,bit]
  split_ifs <;> first | omega | ring1

def fan (n d : ℕ) : Surface n := fun x => profile (width d x.1.val) x.2.val

theorem fan_forward (hd : d < side n) (x : Coord n) :
    ∑ y : Coord n, ((row n d + rot n (fan n d)) ((x,y),false))^2 ≤ (width d x.val:ℝ)⁻¹ := by
  have hh := (width_bound d x).trans hd.le
  refine le_trans (sum_le_sum ?_) (prefix_sq hh)
  intro y _
  have he : x.val < d ↔ 0 < width d x.val := by unfold width; omega
  simp only [Pi.add_apply,row,Bool.false_eq_true,ite_false,rot_at,tailH,headH,fan,step,ite_true,
    Prod.fst_sub,Prod.snd_sub,sub_zero,he,spread_row hh]
  split <;> simp

theorem fan_cross (hd : d < side n) (x : Coord n) :
    ∑ y : Coord n, ((row n d + rot n (fan n d)) ((x,y),true))^2 ≤
      (width d (x-1).val:ℝ)⁻¹ + (width d x.val:ℝ)⁻¹ := by
  have hh := max_le ((width_bound d (x-1)).trans hd.le) ((width_bound d x).trans hd.le)
  obtain ⟨ha,hb⟩ := width_step hd x
  simp only [Pi.add_apply,row,ite_true,zero_add,rot_at,tailV,headV,fan,step,Bool.false_eq_true,
    ite_false,Prod.fst_sub,Prod.snd_sub,sub_zero]
  exact transverse hb ha hh

def logCost (d : ℕ) := 1 + Real.log (1+(d:ℝ))

theorem logCost_pos (d : ℕ) : 0 < logCost d :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by simp))

theorem logCost_mono : Monotone logCost := by
  intro d e h
  unfold logCost
  gcongr

theorem fan_energy (hd : d < side n) :
    Ray.energy (row n d + rot n (fan n d)) ≤ 6 * logCost d := by
  rw [Ray.energy,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib]
  have ht := sum_le_sum (s:=univ) (fun x _ => fan_cross hd x)
  have he := Equiv.sum_comp (Equiv.subRight (1:Coord n))
    (fun x => (width d x.val:ℝ)⁻¹)
  change ∑ x : Coord n, (width d (x-1).val:ℝ)⁻¹ = _ at he
  rw [sum_add_distrib,he] at ht
  have hh := sum_le_sum (s:=univ) (fun x _ => fan_forward hd x)
  unfold logCost
  linarith [width_sum hd]

end QXY.Dipole
