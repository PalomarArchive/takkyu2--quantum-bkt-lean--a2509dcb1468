module

public import QXY.Wave
public import QXY.Soft
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rotating discrete gradients, including a nonzero winding sector. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n : ℕ} {p : ℤ} {f : Plane → ℝ}

abbrev Stream (n : ℕ) := Bond n → ℝ

def unitV : Plane := (0,1)
def unitH : Plane := (1,0)

def left (e : Bond n) : Plane := if e.2 then pick e.1 - unitH else pick e.1
def right (e : Bond n) : Plane := if e.2 then pick e.1 else pick e.1 - unitV

def curl (n : ℕ) : (Plane → ℝ) →ₗ[ℝ] Stream n where
  toFun f e := f (left e) - f (right e)
  map_add' f g := by ext; simp; ring
  map_smul' u f := by ext; simp [mul_sub]

theorem curl_at (f : Plane → ℝ) (e : Bond n) :
    curl n f e = f (left e) - f (right e) := rfl

theorem dual_ends (e : Bond n) :
    sep (left e) (right e) ≤ 1 ∧
    sep (pick e.1) (left e) ≤ 1 ∧ sep (pick e.1) (right e) ≤ 1 := by
  rcases e with ⟨x,i⟩
  cases i <;> simp [sep,left,right,unitH,unitV]

theorem lifted_equal (h : Lifted n p f) {x y : Plane} (he : project n x = project n y) :
    f x = f y + p*((x.2:ℝ)-y.2)/side n := by
  have h' := h y (x-y) (by rw [map_sub,he,sub_self])
  rwa [add_sub_cancel,Prod.snd_sub,Int.cast_sub] at h'

def detrend (p : ℤ) (f : Plane → ℝ) (x : Site n) :=
  f (pick x) - p*((pick x).2:ℝ)/side n

theorem detrend_at (h : Lifted n p f) (x : Plane) :
    detrend p f (project n x) = f x - p*(x.2:ℝ)/side n := by
  unfold detrend
  rw [lifted_equal h (project_pick (project n x))]
  ring

theorem curl_H (h : Lifted n p f) (x : Site n) :
    curl n f (x,false) = detrend p f x - detrend p f (x-step true) + (p:ℝ)/side n := by
  change f (pick x) - f (pick x - unitV) = _
  have he : project n (pick x - unitV) = x-step true := by
    rw [map_sub,project_pick]
    simp [unitV,project,step]
  rw [← he, detrend_at h, detrend,Prod.snd_sub,Int.cast_sub]
  simp only [unitV, Int.cast_one]
  ring

theorem curl_V (h : Lifted n p f) (x : Site n) :
    curl n f (x,true) = detrend p f (x-step false) - detrend p f x := by
  change f (pick x - unitH) - f (pick x) = _
  have he : project n (pick x - unitH) = x-step false := by
    rw [map_sub,project_pick]
    simp [unitH,project,step]
  rw [← he,detrend_at h,detrend,Prod.snd_sub,Int.cast_sub]
  simp only [unitH, Int.cast_zero]
  ring

def source (x : Site n) : Stream n →ₗ[ℝ] ℝ where
  toFun a := a (x,false) - a (x-step false,false) + a (x,true) - a (x-step true,true)
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

theorem source_curl (h : Lifted n p f) (x : Site n) : source x (curl n f) = 0 := by
  simp only [source, LinearMap.coe_mk, AddHom.coe_mk, curl_H h, curl_V h]
  rw [sub_right_comm x]
  ring

def column (n : ℕ) : Coord n := ((side n - 1:ℕ) : Coord n)

def flux (n : ℕ) : Stream n →ₗ[ℝ] ℝ where
  toFun a := ∑ y : Coord n, a ((column n,y),false)
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

theorem flux_curl (h : Lifted n p f) : flux n (curl n f) = (p:ℝ) := by
  change ∑ y : Coord n, curl n f ((column n,y),false) = (p:ℝ)
  simp only [curl_H h, step,ite_true,Prod.mk_sub_mk,sub_zero,sum_add_distrib,
    sum_sub_distrib]
  have he := Equiv.sum_comp (Equiv.subRight (1:Coord n))
    (fun y => detrend p f (column n,y))
  change ∑ y : Coord n, detrend p f (column n,y-1) = _ at he
  rw [he,sub_self,zero_add,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have hs : 0 < (side n:ℝ) := by unfold side; positivity
  field_simp

end QXY.Ray
