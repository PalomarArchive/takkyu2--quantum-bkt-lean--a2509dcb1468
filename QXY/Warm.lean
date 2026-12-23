module

public import QXY.Preparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The nine initial scales, checked with rational arithmetic. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

def seed9 : Scale := ⟨934273583472565200,15887/10000,2304334093593210⟩

theorem seed9_ok : Often seed9 (45725/10^59) := by
  refine Often.of_stable (k := 8) ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ <;> norm_num [seed9,slopeCap,target]

def seed8 : Scale := ⟨1146479919482071,15847/10000,5687127314534⟩

theorem seed8_ok : Often seed8 (18147/10^50) := by
  refine Often.step seed9_ok 933127103552083100 466563551729385150 1150068691687873 8 29
    ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [seed8,seed9,limitEnergy,ticket,stop]

def seed7 : Scale := ⟨2815319248049,15768/10000,28244409218⟩

theorem seed7_ok : Often seed7 (36937/10^43) := by
  refine Often.step seed8_ok 1143664600234022 571832300059828 2833231734870 7 25
    ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [seed7,seed8,limitEnergy,ticket,stop]

def seed6 : Scale := ⟨13840196541,15610/10000,282008068⟩

theorem seed6_ok : Often seed6 (56468/10^37) := by
  refine Often.step seed7_ok 2801479051508 1400739525614 14020855137 6 21
    ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [seed6,seed7,limitEnergy,ticket,stop]

def seed5 : Scale := ⟨138115970,15292/10000,2888064⟩

theorem seed5_ok : Often seed5 (11978/10^31) := by
  refine Often.step seed6_ok 13702080571 6851040285 140004582 5 18
    ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [seed5,seed6,limitEnergy,ticket,stop]

def seed4 : Scale := ⟨1391802,14974/10000,52230⟩

theorem seed4_ok : Often seed4 (10360/10^26) := by
  refine Often.step seed5_ok 136724168 68362084 1426683 5 18
    ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [seed4,seed5,limitEnergy,ticket,stop]

def seed3 : Scale := ⟨24979,14414/10000,1136⟩

theorem seed3_ok : Often seed3 (22046/10^22) := by
  refine Often.step seed4_ok 1366823 594271 25768 4 15
    ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [seed3,seed4,limitEnergy,ticket,stop]

def seed2 : Scale := ⟨518,13774/10000,50⟩

theorem seed2_ok : Often seed2 (28797/10^18) := by
  refine Often.step seed3_ok 24461 12231 555 4 17
    ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [seed2,seed3,limitEnergy,ticket,stop]

def seed1 : Scale := ⟨21,12501/10000,4⟩

theorem seed1_ok : Often seed1 (15583/10^14) := by
  refine Often.step seed2_ok 497 249 25 3 15
    ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [seed1,seed2,limitEnergy,ticket,stop]

def seed0 : Scale := ⟨2,10000/10000,0⟩

theorem seed0_ok : Often seed0 (32000/10^11) := by
  refine Often.head seed1_ok 19 9 22
    ⟨?_,?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [seed0,seed1,limitEnergy,ticket,stop]

end QXY.Rough
