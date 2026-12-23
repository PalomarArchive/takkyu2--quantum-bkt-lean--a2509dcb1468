module

public import QXY.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Box coordinates on the cover and propagation of a local condition along grid edges. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n r : ℕ} {i j : ℤ} {c : Site n}

def spot (c : Site n) (i j : ℤ) := c + project n (i,j)

@[simp] theorem spot_origin (c : Site n) : spot c 0 0 = c := by
  change c + project n 0 = c
  simp

theorem spot_left (c : Site n) (i j : ℤ) :
    spot c i j - step false = spot c (i-1) j := by
  rw [spot,spot,add_sub_assoc]
  congr 1
  simp [project,step]

theorem spot_down (c : Site n) (i j : ℤ) :
    spot c i j - step true = spot c i (j-1) := by
  rw [spot,spot,add_sub_assoc]
  congr 1
  simp [project,step]

theorem spot_dist (c : Site n) (hi : i.natAbs ≤ r) (hj : j.natAbs ≤ r) :
    dist c (spot c i j) ≤ r := by
  have he : project n ((i,j)+pick c) = spot c i j := by rw [map_add,project_pick,add_comm]; rfl
  apply (dist_le (project_pick c) he).trans
  simp only [sep,Prod.fst_add,Prod.snd_add]
  omega

theorem spot_surj {y : Site n} (hy : dist c y ≤ r) :
    ∃ i j : ℤ, i.natAbs ≤ r ∧ j.natAbs ≤ r ∧ spot c i j = y := by
  obtain ⟨v,hv,he⟩ := dist_lift (pick c) y
  rw [project_pick,sep] at he
  refine ⟨v.1-(pick c).1,v.2-(pick c).2,by omega,by omega,?_⟩
  change c + project n (v-pick c) = _
  rw [map_sub,hv,project_pick,add_sub_cancel]

theorem spot_unique {r' : ℕ} {a b : ℤ} (h : r+r' < side n)
    (hi : i.natAbs ≤ r) (hj : j.natAbs ≤ r)
    (ha : a.natAbs ≤ r') (hb : b.natAbs ≤ r') (he : spot c i j = spot c a b) :
    i = a ∧ j = b := by
  have hu := add_left_cancel he
  have hh : (i,j) = (a,b) := by
    by_contra ht
    have hs := wrap_size (n:=n) hu ht
    simp only [sep] at hs
    omega
  exact Prod.mk.inj hh

theorem line_propagate {P : ℤ → Prop} (h : P 0)
    (step_eq : ∀ j : ℤ, j.natAbs ≤ r → (j-1).natAbs ≤ r → (P j ↔ P (j-1))) :
    ∀ i : ℤ, i.natAbs ≤ r → P i := by
  intro i
  induction i using Int.induction_on with
  | zero => exact fun _ => h
  | succ k ih =>
    intro hk
    exact (step_eq _ hk (by omega)).mpr (by convert ih (by omega) using 1; omega)
  | pred k ih =>
    intro hk
    exact (step_eq _ (by omega : (-(k:ℤ)).natAbs ≤ r) hk).mp (ih (by omega))

theorem propagate (P : Site n → Prop) (h : P c)
    (step_eq : ∀ e : Bond n, inner c r e → (P (tail e) ↔ P (head e)))
    {y : Site n} (hy : dist c y ≤ r) : P y := by
  obtain ⟨i,j,hi,hj,rfl⟩ := spot_surj hy
  have hz : P (spot c i 0) := by
    refine line_propagate (P := fun a => P (spot c a 0)) (by simpa) (fun a ha hb => ?_) i hi
    have he := step_eq (spot c a 0,true)
    rw [tailV,headV,spot_left] at he
    exact (he (by rw [inner,tailV,headV,spot_left]; exact
      ⟨spot_dist c hb (by simp),spot_dist c ha (by simp)⟩)).symm
  refine line_propagate (P := fun b => P (spot c i b)) hz (fun b ha hb => ?_) j hj
  have he := step_eq (spot c i b,false)
  rw [tailH,headH,spot_down] at he
  exact he (by rw [inner,tailH,headH,spot_down]; exact ⟨spot_dist c hi ha,spot_dist c hi hb⟩)

end QXY.Dipole
