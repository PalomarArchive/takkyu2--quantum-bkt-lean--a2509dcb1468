module

public import QXY.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Freeze the three streams carrying at least one mark and separate their conserved charges. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse
variable {m n d : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}

variable {s t : Frame n d}

abbrev Tray (n d : ℕ) := Script n d × Script n d × Script n d

def pack (v : Tray n d) (r : Script n d) : Frame n d := fun u =>
  if u.2.1 then if u.2.2 then v.1 u.1 else v.2.1 u.1
  else if u.2.2 then v.2.2 u.1 else r u.1

def splitColors (n d : ℕ) : Tray n d × Script n d ≃ Frame n d where
  toFun p := pack p.1 p.2
  invFun s := ((tone s (true,true),tone s (true,false),tone s (false,true)),tone s clear)
  left_inv _ := rfl
  right_inv s := by funext ⟨a,i,j⟩; cases i <;> cases j <;> rfl

variable (v : Tray n d) (r : Script n d)

@[simp] theorem tone_pack : tone (pack v r) clear = r := rfl

theorem dark {k : Tint} (h : k ≠ clear) (a : Arc n) (r' : Script n d) :
    pack v r (a,k) = pack v r' (a,k) := by
  rcases k with ⟨i,j⟩
  cases i <;> cases j <;> first | rfl | exact False.elim (h rfl)

def trayWt := law 3 v.1 * law 3 v.2.1 * law 3 v.2.2

theorem tray_nn : 0 ≤ trayWt v := by
  have h := (law_weight (I := Arc n) (by norm_num : (0:ℝ) ≤ 3) d).nn
  exact mul_nonneg (mul_nonneg (h _) (h _)) (h _)

theorem pack_law : law 3 (pack v r) = trayWt v * law 3 r := by
  rw [law,Fintype.prod_prod_type]
  unfold trayWt law
  simp only [Fintype.prod_prod_type (α₁ := Bool) (α₂ := Bool),Fintype.prod_bool,pack,ite_true,Bool.false_eq_true,ite_false,
    prod_mul_distrib]
  ring

def trayChange (x : Site n) := delta x v.1 + delta x v.2.1 + delta x v.2.2
def trayWind := (wind false (reading v.1):ℝ) + wind false (reading v.2.1) + wind false (reading v.2.2)

theorem change_pack (x : Site n) :
    changeAt Prod.fst x (pack v r) = delta x r + trayChange v x := by
  rw [changeAt,Fintype.sum_prod_type]
  unfold trayChange delta counts
  simp only [Fintype.sum_prod_type (α₁ := Bool) (α₂ := Bool),Fintype.sum_bool,pack,ite_true,Bool.false_eq_true,ite_false,
    sum_add_distrib]
  ring

theorem wind_pack :
    (wind false (book (pack v r)):ℝ) = (wind false (reading r):ℝ) + trayWind v := by
  unfold trayWind
  simp only [wind,book,List.map_map,reading_sum]
  rw [Fintype.sum_prod_type]
  simp only [Function.comp_apply, Fintype.sum_prod_type (α₁ := Bool) (α₂ := Bool),Fintype.sum_bool,pack,ite_true,
    Bool.false_eq_true,ite_false,sum_add_distrib,Int.cast_add]
  ring

end QXY.Mark
