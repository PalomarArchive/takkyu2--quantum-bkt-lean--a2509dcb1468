module

public import QXY.SquareRows4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational certificates for transitions 7 through 9. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n : ℕ}

def stair7 : Stage :=
  ⟨9806756,18631360,282768/10^5,3112608/10^3,27026515/10^29,51827770/10^33⟩

def stair8 : Stage :=
  ⟨257845170,496076829,289264/10^5,9408923/10^3,15376123/10^32,23352651/10^36⟩

def stair9 : Stage :=
  ⟨7233188192,13950686044,295246/10^5,28420349/10^3,70094705/10^36,38969087/10^40⟩

theorem checked9 : stair9.Ok n := by
  refine from_next stair9 stair10
    248192192127 510335070296 262142878170
    13 5 4371 (1006809/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked10
  all_goals norm_num [stair9,stair10,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked8 : stair8.Ok n := by
  refine from_next stair8 stair9
    6727304608 13950686043 7223381436
    12 4 31033 (1010287/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked9
  all_goals norm_num [stair8,stair9,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked7 : stair7.Ok n := by
  refine from_next stair7 stair8
    238722735 496076828 257354094
    12 4 26574 (1011421/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked8
  all_goals norm_num [stair7,stair8,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

end QXY.Cluster
