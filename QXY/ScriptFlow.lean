module

public import QXY.SpinPath
public import QXY.Channels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Divergence and seam flux of the counts in a script. The convention is row to column. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n d m : ℕ}

def net (s : Script n d) (e : Bond n) : ℤ := (counts s (e,false):ℤ) - counts s (e,true)

theorem sum_base (w : Stream n) (x : Site n) :
    ∑ e : Bond n, bit (x = e.1) * w e = w (x,false) + w (x,true) := by
  rw [Fintype.sum_prod_type]
  simp [bit,ite_mul,add_comm]

theorem sum_tip (w : Stream n) (x : Site n) :
    ∑ e : Bond n, bit (x = tip e) * w e =
      w (x-step false,false) + w (x-step true,true) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib,tip,bit,ite_mul,zero_mul,one_mul,
    ← sub_eq_iff_eq_add]
  simp [add_comm]

theorem source_net (x : Site n) (s : Script n d) :
    source x (realFlow (net s)) = delta x s := by
  let w := realFlow (net s)
  have he (e : Bond n) :
      ∑ i, jump x (e,i) * counts s (e,i) = bit (x = e.1)*w e - bit (x = tip e)*w e := by
    simp only [Fintype.sum_bool,jump,src,dst,ite_true,Bool.false_eq_true,ite_false,
      w,realFlow,net,Int.cast_sub,Int.cast_natCast]
    ring
  rw [delta,Fintype.sum_prod_type]
  simp only [he,sum_sub_distrib,sum_base,sum_tip]
  change w (x,false) - w (x-step false,false) + w (x,true) - w (x-step true,true) = _
  ring

theorem column_iff (x : Coord n) : x.val + 1 = side n ↔ x = column n := by
  have hs : 0 < side n := by unfold side; omega
  constructor
  · intro h
    rw [column,show side n-1=x.val by omega,ZMod.natCast_zmod_val]
  intro h
  rw [h,column,ZMod.val_natCast_of_lt (by omega : side n-1 < side n)]
  omega

theorem flux_net (s : Script n d) :
    flux n (realFlow (net s)) = (wind false (reading s):ℝ) := by
  have he (e : Bond n) :
      ∑ i, (s (e,i)).1 • cross false (e,i) =
        if e.2 = false ∧ e.1.1 = column n then net s e else 0 := by
    simp only [Fintype.sum_bool,cross,coord,Bool.false_eq_true,ite_false,column_iff,ite_true,
      nsmul_eq_mul,net,counts]
    split <;> ring
  rw [wind,reading_sum,Fintype.sum_prod_type]
  simp only [he,Fintype.sum_prod_type,Fintype.sum_bool,Bool.true_eq_false,false_and,ite_false,
    true_and,zero_add]
  simp [flux,realFlow,Int.cast_sum]

def strip (B : Finset (Site n)) (s : Script n d) : Script n d :=
  fun a => if Clear B a.1 then emptySlot d else s a

def free (B : Finset (Site n)) (s : Script n d) : Current n :=
  fun e => if Clear B e then net s e else 0

theorem net_split (B : Finset (Site n)) (s : Script n d) :
    realFlow (net s) = realFlow (free B s) + realFlow (net (strip B s)) := by
  funext e
  by_cases he : Clear B e <;> simp [realFlow,free,net,counts,strip,he,emptySlot]

def demand (σ τ : State m n) (s : Script n d) (x : Site n) :=
  ((τ x).val:ℝ) - (σ x).val - delta x s

theorem fits_net (B : Finset (Site n)) (σ τ : State m n) (s : Script n d) :
    Fits σ τ s ↔ Charges (demand σ τ (strip B s)) (realFlow (free B s)) := by
  unfold Fits Charges demand
  refine forall_congr' fun x => ?_
  rw [← source_net x s,net_split B,map_add,source_net]
  constructor <;> intro h <;> linarith

theorem wind_net (B : Finset (Site n)) (s : Script n d) :
    (wind false (reading s):ℝ) =
      flux n (realFlow (free B s)) + (wind false (reading (strip B s)):ℝ) := by
  rw [← flux_net,net_split B,map_add,flux_net]

end QXY.Ray
