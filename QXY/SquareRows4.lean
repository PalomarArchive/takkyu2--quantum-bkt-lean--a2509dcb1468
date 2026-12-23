module

public import QXY.SquareRows5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational certificates for transitions 10 through 12. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n : ℕ}

def stair10 : Stage :=
  ⟨262400723340,510335070297,299281/10^5,85648076/10^3,15012633/10^39,47144350/10^44⟩

def stair11 : Stage :=
  ⟨12182115765794,23839430084908,302049/10^5,257734418/10^3,16439162/10^43,24832011/10^48⟩

def stair12 : Stage :=
  ⟨718351961052835,1412339690574083,303971/10^5,774840384/10^3,85781567/10^48,46712091/10^53⟩

theorem checked12 : stair12.Ok n := by
  refine from_next stair12 stair13
    52091175203862328 105594690098298737 53503514894436410
    16 6 7837 (1002212/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked13
  all_goals norm_num [stair12,stair13,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked11 : stair11.Ok n := by
  refine from_next stair11 stair12
    694250130244588 1412339690574082 718089560329495
    15 5 36728 (1003176/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked12
  all_goals norm_num [stair11,stair12,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked10 : stair10.Ok n := by
  refine from_next stair10 stair11
    11664547507306 23839430084907 12174882577602
    14 5 20756 (1004613/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked11
  all_goals norm_num [stair10,stair11,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

end QXY.Cluster
