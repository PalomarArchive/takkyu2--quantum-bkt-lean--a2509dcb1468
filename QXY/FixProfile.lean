module

public import QXY.ShareSplit
public import QXY.LocalMarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three marked streams fix the allowances at both endpoints. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}

variable (σ τ : State m n) (v : Tray n d) (r r' : Script n d)
def profile := cardAt σ τ (pack v v.1)

theorem darkAt_pack (a : Arc n) : darkAt (pack v r) a = darkAt (pack v r') a := by
  exact sum_congr rfl fun k hk => by rw [Mark.dark v r (mem_erase.mp hk).1 a r']

theorem profile_pack : cardAt σ τ (pack v r) = profile σ τ v := by
  funext x
  simp only [profile,cardAt,allowance,space,dark,unlit,darkAt_pack v r v.1]

theorem open_pack (x : Site n) :
    openSite σ τ x (pack v r) ↔ openSite σ τ x (pack v r') := by
  simp only [openSite,space,dark,unlit,darkAt_pack v r r']

def issued (x : Site n) (a : Arc n) :=
  if x = src a then Mosaic.offer (profile σ τ v) r a else 1

theorem issued_nn (x : Site n) (a : Arc n) :
    0 ≤ issued σ τ v r x a := by
  unfold issued; split
  · exact Mosaic.offer_nn ..
  exact zero_le_one

theorem grants_pack (x : Site n) :
    grants σ τ x (pack v r) =
      bit (openSite σ τ x (pack v r)) * ∏ a, issued σ τ v r x a := by
  rw [grants,tone_pack,profile_pack,half,prod_filter]
  rfl

theorem issued_strip (B : Finset (Site n)) (x : Site n) (a : Arc n) (ha : ¬Clear B a.1) :
    issued σ τ v (strip B r) x a = issued σ τ v r x a := by
  have he : groupSlots n d (strip B r) a.1 = groupSlots n d r a.1 := by
    simp [groupSlots,Ray.strip,ha]
  rw [issued,issued,Mosaic.offer,Mosaic.offer,he]

end QXY.Weave
