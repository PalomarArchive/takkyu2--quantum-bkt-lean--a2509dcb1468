module

public import QXY.FilmIntervals
public import QXY.WidthTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Thirty pairs of exactly specified Gaussian atoms. All decisions below use integer arithmetic. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
variable {A B : List Dot} {o : Dot} {f g : Dot → ℝ}

def dots : List Dot := [
  ⟨120,0,0,5666220262476331119639989256598847488⟩,
  ⟨120,48,0,188478876177979202479267334011748352⟩,
  ⟨120,104,0,235782563772502729271238646038528⟩,
  ⟨156,56,0,14039746765262326179072945105666048⟩,
  ⟨156,152,0,267348017721824954043565342720⟩,
  ⟨156,160,0,840123388330598378963417956352⟩,
  ⟨156,192,0,15716510365155349417793945600⟩,
  ⟨156,200,0,1336930430071569453233995776⟩,
  ⟨156,232,0,59870934580755129484443648⟩,
  ⟨156,240,0,2482942246777871392571392⟩,
  ⟨156,272,0,62626034346034523537408⟩,
  ⟨156,280,0,27411276228111133310976⟩,
  ⟨200,0,0,669168432120124916248428391318945792⟩,
  ⟨200,64,0,22675270497718469458147610055409664⟩,
  ⟨200,136,0,32889816309030699061666757214208⟩,
  ⟨200,144,0,4597252403593529097911451779072⟩,
  ⟨250,0,0,464561623817360727226959544847433728⟩,
  ⟨250,136,0,16698764848309395120311563714560⟩,
  ⟨290,64,0,2921033438106006385048543748423680⟩,
  ⟨290,136,0,48761543056175704420703166005248⟩,
  ⟨370,64,0,9635714180840551563083772636168192⟩,
  ⟨370,128,0,67109741759531295770432600276992⟩,
  ⟨470,0,0,129177960276483994637974601897869312⟩,
  ⟨470,128,0,30006473447835749323315636862976⟩,
  ⟨580,32,0,50644414924413167470101867316379648⟩,
  ⟨580,56,0,14971075531609208902731515167768576⟩,
  ⟨580,64,0,1024048320033786414270081021247488⟩,
  ⟨580,80,0,389632038819186389502935835869184⟩,
  ⟨580,88,0,1403285443488785625222008633556992⟩,
  ⟨580,112,0,190639485580020432657369939312640⟩]

def painting := twins dots
def shortTilt : Tilt := ⟨207,159⟩
def longTilt : Tilt := ⟨296,180⟩

def basic (o : Dot) : Bool := 120 ≤ o.d && o.d ≤ 580 && 0 < o.a

theorem dots_good : Good dots := by
  have hh : dots.all basic = true := by decide +kernel
  refine ⟨fun o ho => ?_,by unfold dots; simp⟩
  have he := List.all_eq_true.mp hh o ho
  simp only [basic,Bool.and_eq_true,decide_eq_true_eq] at he
  exact ⟨he.1.1,he.1.2,he.2⟩

def mural : Pixel (Fin painting.length) := dots_good.paired.film

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

theorem testShort : Cascade.scan (shortTilt.test painting) 128 = true := by decide +kernel
theorem testLong : Cascade.scan (longTilt.test painting) 128 = true := by decide +kernel

end QXY.Mosaic
