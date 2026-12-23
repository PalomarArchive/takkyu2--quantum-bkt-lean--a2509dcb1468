module

public import QXY.CycleGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reflect a finite line onto a cycle with both endpoints doubled. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m r h i j k N : ℕ} {a b c t z : ℝ} {f g : ℕ → ℝ}

def backIndex (N i : ℕ) := if i < N then i else 2*N-1-i
def reflected (N : ℕ) [NeZero N] (f : ℕ → ℝ) (i : ZMod (2*N)) :=
  f (backIndex N i.val)

variable [NeZero N]

theorem double_index (F : ZMod (2*N) → ℝ) :
    ∑ i, F i = ∑ i ∈ range N, F i + ∑ i ∈ range N, F (↑(2*N-1-i:ℕ)) := by
  have hh : ∑ i, F i = ∑ j ∈ range (2*N), F j := by
    refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt) ?_ ?_ ?_
    · intro i _ j _ he
      rw [← ZMod.natCast_zmod_val i,← ZMod.natCast_zmod_val j,he]
    · intro j hj
      exact ⟨j,mem_univ _,(ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (mem_range.mp hj))⟩
    intro i _
    rw [ZMod.natCast_zmod_val]
  rw [hh,show range (2*N)=range (N+N) by rw [two_mul],sum_range_add,
    ← sum_range_reflect (fun i => F (↑(N+i:ℕ))) N]
  congr 1
  exact sum_congr rfl fun i hi => by rw [show N+(N-1-i) = 2*N-1-i by
    have := mem_range.mp hi; omega]

theorem reflected_first (hi : i < N) :
    reflected N f i = f i := by
  rw [reflected,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),backIndex,ite_eq_left hi]

theorem reflected_second (hi : i < N) :
    reflected N f (↑(2*N-1-i:ℕ)) = f i := by
  rw [reflected,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  congr 1
  unfold backIndex
  split <;> omega

theorem reflected_last :
    reflected N f (↑(N-1:ℕ)+1) = f (N-1) := by
  have hh := NeZero.pos N
  rw [← Nat.cast_add_one,show N-1+1=N by omega]
  simpa only [show 2*N-1-(N-1)=N by omega] using
    (reflected_second (f:=f) (N:=N) (i:=N-1) (by omega))

theorem reflected_end :
    reflected N f (↑(2*N-1:ℕ)+1) = f 0 := by
  have hh := NeZero.pos N
  rw [← Nat.cast_add_one,show 2*N-1+1=2*N by omega,reflected,
    ZMod.val_natCast,Nat.mod_self,backIndex,ite_eq_left hh]

theorem reflected_sum (F : ℝ → ℝ) :
    ∑ i, F (reflected N f i) = 2 * ∑ i ∈ range N, F (f i) := by
  rw [double_index,two_mul (∑ i ∈ range N, F (f i))]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [reflected_first (mem_range.mp hi)]
  exact sum_congr rfl fun i hi => by rw [reflected_second (mem_range.mp hi)]

theorem reflected_grad :
    ∑ i, (reflected N f (i+1) - reflected N f i)^2 =
      2 * ∑ i ∈ range (N-1), (f (i+1)-f i)^2 := by
  have hn := NeZero.pos N
  have hr : range N = range (N-1+1) := by rw [Nat.sub_add_cancel hn]
  rw [double_index,two_mul (∑ i ∈ range (N-1), (f (i+1)-f i)^2)]
  congr 1
  · rw [hr,sum_range_succ,reflected_last,reflected_first (show N-1 < N by omega),
      sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
    refine sum_congr rfl fun i hi => ?_
    have he := mem_range.mp hi
    rw [← Nat.cast_add_one,reflected_first (show i+1<N by omega),reflected_first (show i<N by omega)]
  rw [hr,sum_range_succ',Nat.sub_zero,reflected_end,
    show reflected N f (↑(2*N-1:ℕ)) = f 0 by simpa using reflected_second (f:=f) hn,
    sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  refine sum_congr rfl fun i hi => ?_
  have he := mem_range.mp hi
  rw [← Nat.cast_add_one,show 2*N-1-(i+1)+1=2*N-1-i by omega,
    reflected_second (show i<N by omega),reflected_second (show i+1<N by omega),sub_sq_comm]

end QXY.Rings
