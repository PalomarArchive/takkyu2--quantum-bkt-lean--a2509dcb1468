module

public import QXY.SquareRows3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational certificates for transitions 4 through 6. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n : ℕ}

def stair4 : Stage :=
  ⟨2625,4749,238054/10^5,108821/10^3,62122994/10^21,69179248/10^24⟩

def stair5 : Stage :=
  ⟨33254,61258,257178/10^5,335037/10^3,15880989/10^23,91514474/10^27⟩

def stair6 : Stage :=
  ⟨491076,915645,272876/10^5,1025258/10^3,28889238/10^26,71262709/10^30⟩

theorem checked6 : stair6.Ok n := by
  refine from_next stair6 stair7
    8857858 18631359 9773502
    11 4 7520 (1017963/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked7
  all_goals norm_num [stair6,stair7,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked5 : stair5.Ok n := by
  refine from_next stair5 stair6
    427194 915644 488451
    10 3 30043 (1030066/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked6
  all_goals norm_num [stair5,stair6,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked4 : stair4.Ok n := by
  refine from_next stair4 stair5
    28255 61257 33003
    10 3 18719 (1039391/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked5
  all_goals norm_num [stair4,stair5,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

end QXY.Cluster
