module

public import QXY.SiteTensor
public import QXY.Cut
public import QXY.Earlier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scaled spin amplitudes, including the walls of the finite spin interval. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix

variable {m n : ℕ}

def amp (m : ℕ) (v : ℝ) := Real.sqrt (v*(2*cap m - v)) / cap m

theorem amp_nn (m : ℕ) (v : ℝ) : 0 ≤ amp m v :=
  div_nonneg (Real.sqrt_nonneg _) (cap_pos _).le

theorem amp_le (m : ℕ) (v : ℝ) : amp m v ≤ 1 := by
  rw [amp,div_le_iff₀ (cap_pos _),one_mul,Real.sqrt_le_iff]
  exact ⟨(cap_pos _).le,by nlinarith [sq_nonneg (v-cap m)]⟩

theorem cap_twice (m : ℕ) : 2 * cap m = m + 2 := by unfold cap spin; ring

theorem cap_amp (m : ℕ) (v : ℝ) :
    cap m * amp m v = Real.sqrt (v*(m+2-v)) := by
  rw [amp,cap_twice,mul_div_cancel₀ _ (cap_pos _).ne']

def hit (x : Site n) (a : Arc n) := x = src a ∨ x = dst a
def near (x : Site n) := incident {x}

theorem near_card (x : Site n) : (near x).card ≤ 8 := by
  simpa [near] using incident_card {x}

theorem mem_near {x : Site n} {a : Arc n} : a ∈ near x ↔ hit x a := by
  simp [near,incident,hit,eq_comm]

def jump (x : Site n) (a : Arc n) : ℝ := bit (x = src a) - bit (x = dst a)
def sizeAt (m : ℕ) (x : Site n) (a : Arc n) := if hit x a then cap m else 1
def unitAt (m : ℕ) (x : Site n) (a : Arc n) (v : ℝ) :=
  if hit x a then amp m (v + bit (x = src a)) else 1

theorem unit_nn (m : ℕ) (x : Site n) (a : Arc n) (v : ℝ) : 0 ≤ unitAt m x a v := by
  unfold unitAt
  split
  · exact amp_nn ..
  exact zero_le_one

theorem unit_le (m : ℕ) (x : Site n) (a : Arc n) (v : ℝ) : unitAt m x a v ≤ 1 := by
  unfold unitAt
  split
  · exact amp_le ..
  exact le_rfl

theorem plus_action (r : Digit m) (g : ℝ → ℝ) :
    ∑ u : Digit m, plus m r u * g u.val =
      cap m * amp m r.val * g ((r.val:ℝ)-1) := by
  rw [cap_amp]
  by_cases hr : r.val = 0
  · simp [plus,hr]
  let t : Digit m := ⟨r.val-1,by have := r.isLt; omega⟩
  have ht : r.val = t.val+1 := by simp only [t]; omega
  rw [sum_eq_single_of_mem t (mem_univ _) (fun b _ hb => by
    simp [plus,show r.val ≠ b.val + 1 by intro he; exact hb (Fin.ext (by omega))])]
  rw [plus,Matrix.of_apply,ite_eq_left ht]
  have he : (r.val:ℝ) = (t.val:ℝ)+1 := by exact_mod_cast ht
  rw [he,add_sub_cancel_right,show (m:ℝ)+2-(t.val+1)=m+1-t.val by ring]

theorem minus_action (r : Digit m) (g : ℝ → ℝ) :
    ∑ u : Digit m, (plus m)ᵀ r u * g u.val =
      cap m * amp m ((r.val:ℝ)+1) * g ((r.val:ℝ)+1) := by
  rw [cap_amp]
  by_cases hr : r.val+1 < m+2
  · let t : Digit m := ⟨r.val+1,hr⟩
    rw [sum_eq_single_of_mem t (mem_univ _) (fun b _ hb => by
      simp [plus,show b.val ≠ r.val + 1 by intro he; exact hb (Fin.ext he)])]
    simp only [t,transpose_apply,plus,Matrix.of_apply,ite_true,Nat.cast_add,Nat.cast_one]
    rw [show (m:ℝ)+2-(r.val+1)=m+1-r.val by ring]
  have hr' : (r.val:ℝ)+1 = m+2 := by exact_mod_cast (show r.val+1 = m+2 by have := r.isLt; omega)
  have he (b : Digit m) : b.val ≠ r.val+1 := by have := b.isLt; omega
  simp [hr',plus,he]

theorem action (x : Site n) (a : Arc n) (r : Digit m) (g : ℝ → ℝ) :
    ∑ u : Digit m, localHop m x a r u * g u.val =
      sizeAt m x a * unitAt m x a r.val * g ((r.val:ℝ)+jump x a) := by
  by_cases hs : x = src a
  · subst x
    simpa [local_src,sizeAt,unitAt,hit,jump,bit,src_ne_dst] using minus_action r g
  by_cases hd : x = dst a
  · subst x
    simpa [local_dst,sizeAt,unitAt,hit,jump,bit,hs,sub_eq_add_neg] using plus_action r g
  simp [local_away m x a hd hs,sizeAt,unitAt,hit,jump,bit,hd,hs,Matrix.one_apply]

end QXY.Ray
