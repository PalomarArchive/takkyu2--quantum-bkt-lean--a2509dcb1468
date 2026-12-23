module

public import QXY.StarterBook
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last finite transitions and entrance to the stable regime. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n : ℕ}

def stair16 : Stage :=
  ⟨311976040249458573244803,621715775524713539901295,306538/10^5,62938127222/10^3,51293197/10^70,33205291/10^78⟩

def stair17 : Stage :=
  ⟨208101024922929955254928698,415578097765360993363367790,306588/10^5,188824451767/10^3,11872583/10^77,14986274/10^86⟩

def stair18 : Stage :=
  ⟨266994465247123511537086107888,533572728444401163163662358381,306607/10^5,566484684769/10^3,37903299/10^86,21347354/10^96⟩

theorem checked18 : stair18.Ok n := by
  apply last_stage
  norm_num [Late,ceiling,regularRate,largeRate,stair18]

theorem checked17 : stair17.Ok n := by
  refine from_next stair17 stair18
    266578575173317901085149495296 533572728444401163163662358380 266994153271083262078512863085
    29 10 14093 (1000030/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked18
  all_goals norm_num [stair17,stair18,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked16 : stair16.Ok n := by
  refine from_next stair16 stair17
    207478190994918139911733248 415578097765360993363367789 208099906770442853451634542
    26 9 16479 (1000080/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked17
  all_goals norm_num [stair16,stair17,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

end QXY.Cluster
