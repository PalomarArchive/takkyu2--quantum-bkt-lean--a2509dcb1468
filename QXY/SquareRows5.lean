module

public import QXY.SquareRows6
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational certificates for transitions 13 through 15. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n : ℕ}

def stair13 : Stage :=
  ⟨53515697010202204,105594690098298738,305318/10^5,2327949046/10^3,19401413/10^52,24150039/10^58⟩

def stair14 : Stage :=
  ⟨6209176915950428692,12311322437880452977,306003/10^5,6989066400/10^3,10957110/10^57,41828431/10^64⟩

def stair15 : Stage :=
  ⟨1118152487101803294156,2223886620371705730928,306356/10^5,20975236627/10^3,15819895/10^63,11640895/10^70⟩

theorem checked15 : stair15.Ok n := by
  refine from_next stair15 stair16
    309745944452170917085184 621715775524713539901294 311969831072542622816111
    22 8 4943 (1000296/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked16
  all_goals norm_num [stair15,stair16,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked14 : stair14.Ok n := by
  refine from_next stair14 stair15
    1105787648966912638976 2223886620371705730927 1118098971404793091952
    20 7 20855 (1000575/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked15
  all_goals norm_num [stair14,stair15,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked13 : stair13.Ok n := by
  refine from_next stair13 stair14
    6102863873891077120 12311322437880452976 6208458563989375857
    18 6 36763 (1001121/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked14
  all_goals norm_num [stair13,stair14,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

end QXY.Cluster
