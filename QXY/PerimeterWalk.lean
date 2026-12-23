module

public import QXY.BoxGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Index the lattice sites at distance m by a cycle of length 8m. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}

def visit (m j : ℕ) : Plane :=
  if j < 2*m then ((j:ℤ)-m, -(m:ℤ))
  else if j < 4*m then ((m:ℤ), (j:ℤ)-3*m)
  else if j < 6*m then (5*m-(j:ℤ), (m:ℤ))
  else (-(m:ℤ), 7*m-(j:ℤ))

theorem visit_lev {j : ℕ} (hj : j < 8*m) : lev (visit m j) = m := by
  rw [lev_eq]
  unfold visit
  split_ifs <;> simp only <;> omega

theorem visit_inj {i j : ℕ} (hi : i < 8*m) (hj : j < 8*m)
    (he : visit m i = visit m j) : i = j := by
  unfold visit at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

theorem visit_surj (hm : 0 < m) (hx : lev x = m) :
    ∃ i < 8*m, visit m i = x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := rim_cases hx
  by_cases h : x.2 = -(m:ℤ) ∧ x.1 < m
  · refine ⟨(x.1+m).toNat,by omega,?_⟩
    rw [visit,ite_eq_left (by omega)]
    apply Prod.ext <;> simp only <;> omega
  by_cases k : x.1 = m ∧ x.2 < m
  · refine ⟨(x.2+3*m).toNat,by omega,?_⟩
    rw [visit,ite_eq_right (by omega),ite_eq_left (by omega)]
    apply Prod.ext <;> simp only <;> omega
  by_cases l : x.2 = m ∧ -(m:ℤ) < x.1
  · refine ⟨(5*m-x.1).toNat,by omega,?_⟩
    rw [visit,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    apply Prod.ext <;> simp only <;> omega
  refine ⟨(7*m-x.2).toNat,by omega,?_⟩
  rw [visit,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  apply Prod.ext <;> simp only <;> omega

abbrev Wheel (m : ℕ) := ZMod (8*m)
def point (j : Wheel m) := visit m j.val

variable [NeZero m]

theorem point_lev (j : Wheel m) : lev (point j) = m := visit_lev j.val_lt

theorem point_inj : Function.Injective (point (m:=m)) :=
  fun _ _ h => ZMod.val_injective _ (visit_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

theorem point_onto (h : lev x = m) : ∃ j : Wheel m, point j = x := by
  obtain ⟨i,hi,rfl⟩ := visit_surj (NeZero.pos _) h
  exact ⟨i,by rw [point,ZMod.val_natCast_of_lt hi]⟩

omit [NeZero m] in
theorem visit_along {i : ℕ} (hi : i+1 < 8*m) : along (visit m i) (visit m (i+1)) := by
  unfold visit
  split_ifs <;> simp only [along,and_true] <;> omega

theorem point_along (j : Wheel m) : along (point j) (point (j+1)) := by
  have h : (j.val+1:ℕ) = 8*m ∨ j.val+1 < 8*m := (Nat.succ_le_of_lt j.val_lt).eq_or_lt
  have he : j+1 = ((j.val+1:ℕ):Wheel m) := by simp
  rw [point,point,he]
  rcases h with h|h
  · rw [h,ZMod.natCast_self,ZMod.val_zero]
    unfold visit
    split_ifs <;> simp only [along] <;> omega
  rw [ZMod.val_natCast_of_lt h]
  exact visit_along h

end QXY.Rings
