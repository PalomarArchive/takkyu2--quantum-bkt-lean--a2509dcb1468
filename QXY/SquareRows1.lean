module

public import QXY.SquareRows2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational certificates for transitions 1 through 3. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n : ℕ}

def stair2 : Stage :=
  ⟨31,53,178727/10^5,10976/10^3,31207936/10^16,99548096/10^19⟩

def stair3 : Stage :=
  ⟨251,440,213526/10^5,34971/10^3,16764972/10^18,33075934/10^21⟩

theorem checked3 : stair3.Ok n := by
  refine from_next stair3 stair4
    2155 4748 2594
    10 3 4425 (1055874/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked4
  all_goals norm_num [stair3,stair4,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked2 : stair2.Ok n := by
  refine from_next stair2 stair3
    194 439 246
    10 2 28368 (1093023/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked3
  all_goals norm_num [stair2,stair3,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

theorem checked1 : stepZero.Ok n := by
  refine from_next stepZero stair2
    24 52 29
    11 2 11460 (1156406/10^6)
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked2
  all_goals norm_num [stepZero,stair2,Rough.ticket,volume,normalCost,largeCost,
    onset,reserve,extraLog,gapFee,paceBound]

end QXY.Cluster
