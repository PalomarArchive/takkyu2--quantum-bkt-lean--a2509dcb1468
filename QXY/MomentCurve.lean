module

public import QXY.MomentTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiating one letter of a homogeneous row sum on the real cube. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

variable {J : Type} {U : Finset J} {q : J → ℝ} {X : J → I → ℝ} {M : ℝ}
variable {F : Mark.Field I} {t : I → ℝ}

def ramp (i : I) (v : ℝ) (j : I) := if j = i then v else 1
def clockLine (w : I → ℝ) (i : I) (v : ℝ) (j : I) := ramp i v j * w j
def homogeneous (S : Finset I) (b : I → I → ℝ) (w : I → ℝ) (m : ℕ) :=
  avg S w fun j => rowVal S b w j ^ (m+1)

theorem line_slope (hi : w i = 1) (v : ℝ) (j : I) :
    HasDerivAt (fun r => clockLine w i r j) (bit (j=i)) v := by
  by_cases he : j = i
  · subst j
    simpa [clockLine,ramp,hi,bit] using hasDerivAt_id' v
  simpa [clockLine,ramp,he,bit] using hasDerivAt_const v (w j)

theorem row_slope (hi : i ∈ S) (hw : w i = 1) (b : I → I → ℝ) (v : ℝ) (j : I) :
    HasDerivAt (fun r => rowVal S b (clockLine w i r) j) (b j i) v := by
  have h := HasDerivAt.fun_sum (u:=S)
    (A:=fun k r => clockLine w i r k * b j k) (A':=fun k => bit (k=i)*b j k)
    (fun k _ => (line_slope hw v k).mul_const _)
  rw [sum_eq_single_of_mem i hi (fun k _ h => by rw [bit_false h,zero_mul]),
    bit_true rfl,one_mul] at h
  exact h

theorem power_slope (hi : i ∈ S) (hw : w i = 1) (b : I → I → ℝ) (v : ℝ) (m : ℕ) :
    HasDerivAt (fun r => homogeneous S b (clockLine w i r) m)
      (rawSlope S b (clockLine w i v) i m) v := by
  let X := clockLine w i
  let R (r j) := rowVal S b (X r) j
  have hs : HasDerivAt (fun r => ∑ j ∈ S, X r j * R r j ^ (m+1))
      (∑ j ∈ S, (bit (j=i)*R v j ^ (m+1) +
        X v j * ((((m:ℝ)+1)*R v j^m)*b j i))) v := by
    apply HasDerivAt.fun_sum (A:=fun j r => X r j * R r j ^ (m+1))
      (A':=fun j => bit (j=i)*R v j ^ (m+1) + X v j * ((((m:ℝ)+1)*R v j^m)*b j i))
    intro j _
    simpa only [Nat.cast_succ,Nat.add_sub_cancel,Pi.mul_def,Pi.pow_def,X,R] using
      (line_slope hw v j).mul ((row_slope hi hw b v j).pow (m+1))
  rw [sum_add_distrib,sum_eq_single_of_mem i hi
    (fun j _ h => by rw [bit_false h,zero_mul]),bit_true rfl,one_mul] at hs
  convert hs using 1 <;> try rfl
  rw [rawSlope,avg,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  unfold R X
  ring

end QXY.Cascade
