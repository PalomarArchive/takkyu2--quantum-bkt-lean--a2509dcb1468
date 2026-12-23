module

public import QXY.OpenChannels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same channel law with both signs of an off-diagonal source. The intermediate ensemble includes all integral sectors. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n : ℕ} {x : Site n}

def changed (x : Site n) (D : Site n → ℝ) (t : ℝ) (y : Site n) :=
  D y + t * chargePair x y

@[simp] theorem changed_zero (x : Site n) (D : Site n → ℝ) : changed x D 0 = D := by
  funext y
  simp [changed]

def sector (D : Site n → ℝ) (v : Stream n) := source 0 v - D 0
def mobile (X : Finset (Site n)) (x : Site n) (D : Site n → ℝ) (v : Stream n) :=
  condition X (changed x D (sector D v)) v

def bridge (C : Channels n) (D : Site n → ℝ) (hx : x ≠ 0) : Zone n where
  P := (route x).P
  whole := (route x).full
  M := corridor C 0
  W := sector D
  rotates f v := by simp [sector,rot_source]
  adds v := by simp only [sector,map_add,path_unit hx]; ring
  budget := lengthCost x

theorem mobile_free (hx : x ≠ 0) (X : Finset (Site n)) (D : Site n → ℝ) :
    Free (route x).P X (mobile X x D) := by
  intro k f hf h v
  have hh : sector D (v + via (route x).P k f) = sector D v + k := by
    rw [sector,sector,map_add,via_source,path_unit hx]
    ring
  have he : Charges (changed x D (sector D (v+via (route x).P k f))) (v+via (route x).P k f)
      ↔ Charges (changed x D (sector D v)) v := by
    refine forall_congr' fun y => ?_
    rw [map_add,via_source,Path.unit,hh,changed,changed,add_mul,← add_assoc,add_left_inj]
  rw [mobile,mobile,condition,condition,integers_add (via_integer (route x).full hf),he,
    via_blocked _ h]

theorem mobile_density (C : Channels n) (x : Site n) (D : Site n → ℝ) :
    Density (corridor C 0).w (mobile C.B x D) := by
  let M := corridor C 0
  let a := mobile C.B x D
  let F := fun v => M.w v * a v
  have hh : Function.support F ⊆ Set.range realFlow :=
    fun v hv => condition_support C.B (changed x D (sector D v)) M.w hv
  have hw := weight_product (D:=fun _ => ℤ) (w:=channel C) (channel_weight C)
  have hu : Summable (F ∘ realFlow) := by
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (M.pos _).le (bit_nn _))
      (fun z => ?_) hw.sum
    simp only [Function.comp_apply,F,M,a,mobile,corridor_eq,transport]
    exact mul_le_of_le_one_right (hw.nn z) (bit_le _)
  refine ⟨fun v => bit_nn _,?_⟩
  exact (realFlow_inj.hasSum_iff (f:=F) (fun v hv => not_ne_iff.mp
    fun hg => hv (hh hg)) |>.mp hu.hasSum).summable

theorem slice_mobile (hx : x ≠ 0) (X : Finset (Site n)) (D : Site n → ℝ) (t : ℝ) :
    slice (sector D) t (mobile X x D) = condition X (changed x D t) := by
  funext v
  rw [slice]
  split
  · next h => rw [mobile,h]
  · next h =>
      have he : ¬ Charges (changed x D t) v := by
        intro hc
        have hu := hc 0
        rw [changed,chargePair,unitAt,unitAt,bit_true rfl,bit_false hx.symm] at hu
        apply h
        rw [sector,hu]
        ring
      simp [condition,bit,he]

theorem mobile_count (C : Channels n) (hx : x ≠ 0) (D : Site n → ℝ) (t : ℝ) :
    count (corridor C 0).w (sector D) (mobile C.B x D) t = ∑' z, transport C (changed x D t) z := by
  rw [count,slice_mobile hx,massOf,← realFlow_inj.tsum_eq
    (condition_support C.B (changed x D t) (corridor C 0).w)]
  exact tsum_congr (corridor_eq C 0 _)

theorem channel_source (C : Channels n) (hx : x ≠ 0) (D : Site n → ℝ) :
    prize (route x).trial C.B * reward (lengthCost x) * (∑' z, transport C D z) ≤
      (∑' z, transport C (changed x D 1) z) + (∑' z, transport C (changed x D (-1)) z) := by
  have ht := pay (Z:=bridge C D hx) (route x).trial (mobile_density C x D) (mobile_free hx C.B D)
  simpa only [score,bridge,mobile_count C hx,changed_zero] using ht

end QXY.Dipole
