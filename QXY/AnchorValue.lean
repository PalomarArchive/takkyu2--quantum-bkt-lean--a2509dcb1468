module

public import QXY.RepairCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded constant for each local correction and a uniform bound on its oscillation. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

variable {c : ℝ}

structure Anchor (m : ℕ) (f : Plane → ℝ) (c : ℝ) : Prop where
  rat : Ratio c
  inside : ∀ a b, Between m f a b → a ≤ c ∧ c ≤ b
  price : pitch m ^ 2 * variance m f c ≤ series (rim m) f

theorem near_cost (h : Slope f L) (hl : 0 ≤ L) (hh : sep x y ≤ 1) :
    |f x-f y| ≤ L := by
  simpa using (h x y).trans
    (mul_le_mul_of_nonneg_right (show (sep x y:ℝ) ≤ 1 by exact_mod_cast hh) hl)

theorem Anchor.diff (ha : Anchor m f c) (h : Slope f L) (hl : 0 ≤ L)
    (hx : lev x ≤ m) : |f x-c| ≤ (2*m:ℝ)*L := by
  have ht : Between m f (f x-(2*m:ℝ)*L) (f x+(2*m:ℝ)*L) := by
    intro y hy
    have hr : (sep y x:ℝ) ≤ 2*m := by
      have hs := sep_tri y 0 x
      rw [sep_symm 0 x] at hs
      unfold lev at hx hy
      exact_mod_cast (show sep y x ≤ 2*m by omega)
    have hh := abs_le.mp ((h y x).trans (mul_le_mul_of_nonneg_right hr hl))
    constructor <;> linarith
  obtain ⟨h₁,h₂⟩ := ha.inside _ _ ht
  rw [abs_le]; constructor <;> linarith

theorem anchor_mean [NeZero m] (hm : 2 ≤ m) (hf : Simple f) :
    Anchor m f (mean (circuit m f)) where
  rat := (ration_total (s:=univ) (v:=circuit m f) (fun _ _ => hf _)).div (ration_nat _)
  inside := fun _ _ h => center_lies _ fun i => h _ (point_lev i).le
  price := perimeter_cost hm _

theorem extend_slope (hp : Pace m z w) (ha : Anchor m f c) (h : Slope f L)
    (hl : 0 ≤ L) (hg : Shield r (m-1) z L f g) (hx : sep x y ≤ 1)
    (he : m ≤ lev x) (hy : lev y < m) :
    |w*f x - (g y+(w-z)*c)| ≤ (w+2)*L := by
  have ht : lev x ≤ sep x y + lev y := sep_tri x y _
  have hu : lev x ≤ m := by omega
  have hk : m-1 ≤ lev y := by omega
  rw [hg.rim _ hk,show w*f x-(z*f y+(w-z)*c)=z*(f x-f y)+(w-z)*(f x-c) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp.source,abs_of_nonneg (sub_nonneg.mpr hp.advance)]
  have h₁ := mul_le_mul_of_nonneg_left (near_cost h hl hx) hp.source
  have h₂ := mul_le_mul_of_nonneg_left (ha.diff h hl hu) (sub_nonneg.mpr hp.advance)
  linarith only [hl,h₁,h₂,mul_le_mul_of_nonneg_right hp.advance hl,
    mul_le_mul_of_nonneg_right hp.slope hl]

end QXY.Rings
