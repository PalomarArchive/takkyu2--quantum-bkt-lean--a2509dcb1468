module

public import QXY.CurrentSym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-point insertion whose reward is a power of the torus distance. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n : ℕ}

theorem short_row (z : Coord n) :
    Route 0 (z,0) (6*logCost (rad z)) := by
  by_cases he : z.val ≤ side n - z.val
  · rw [rad,min_eq_left he]
    exact ⟨row n z.val,fan n z.val,row_integer _ _,row_source _,fan_energy z.val_lt⟩
  have hz : z ≠ 0 := by intro h; simp [h] at he
  let _ : NeZero z := ⟨hz⟩
  have hh : Route 0 (-z,0) (6*logCost (-z).val) :=
    ⟨row n (-z).val,fan n (-z).val,row_integer _ _,row_source _,fan_energy (-z).val_lt⟩
  rw [rad,min_eq_right (le_of_not_ge he),← ZMod.val_neg_of_ne_zero z]
  have hv := hh.reverse.translate (z,0)
  rw [show ((-z,0) : Site n) + (z,0) = 0 by ext <;> simp,zero_add] at hv
  exact hv

theorem cross_torus (x : Site n) : Route 0 x (24*logCost (R x)) := by
  have h₁ := short_row x.1
  have h₂ : Route (x.1,0) x (6*logCost (rad x.2)) := by
    simpa using (short_row x.2).reflect.translate (x.1,0)
  obtain ⟨P,f,hp,hs,he⟩ := h₁.join h₂
  have hm := logCost_mono (le_max_left (rad x.1) (rad x.2))
  have hn := logCost_mono (le_max_right (rad x.1) (rad x.2))
  exact ⟨P,f,hp,hs,he.trans (by unfold R; linarith)⟩

def lengthCost (x : Site n) := 192 * logCost (R x)

def chargePair (x y : Site n) := unitAt 0 y - unitAt x y

structure Path (x : Site n) where
  P : Stream n
  full : IntegerFlow P
  unit : ∀ y, source y P = chargePair x y
  trial : Trial P (lengthCost x)
  endsAt : trial.point = x

theorem path_exists (x : Site n) : Nonempty (Path x) := by
  obtain ⟨P,f,hp,hs,he⟩ := cross_torus x
  have h : 0 < lengthCost x := mul_pos (by norm_num) (logCost_pos _)
  refine ⟨⟨P,hp,hs,⟨f,x,?_,h,?_⟩,rfl⟩⟩
  · intro y hy hx
    rw [hs,unitAt,unitAt,bit_false hy,bit_false hx,sub_zero]
  exact (div_le_iff₀ h).mpr (by unfold lengthCost; linarith)

def route (x : Site n) : Path x := Classical.choice (path_exists x)

theorem path_unit {x : Site n} (hx : x ≠ 0) (p : Path x) : source 0 p.P = 1 := by
  rw [p.unit,chargePair,unitAt,unitAt,bit_true rfl,bit_false hx.symm,sub_zero]

theorem reward_path (x : Site n) :
    reward (lengthCost x) = reward 192 * (1+(R x:ℝ)) ^ (-(384*softness) : ℝ) := by
  have hp : 0 < 1+(R x:ℝ) := by positivity
  rw [reward,reward,lengthCost,logCost,Real.rpow_def_of_pos hp,mul_assoc,← Real.exp_add]
  congr 2
  ring

end QXY.Dipole
