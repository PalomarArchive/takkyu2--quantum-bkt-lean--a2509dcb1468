module

public import QXY.FirstAnchor
public import QXY.ShieldStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform repair on the first two shells with attenuation two thirds. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def initial (f : Plane → ℝ) :=
  extendAt 2 0 (2/3) (axisMean f) f (fun _ => 0)

theorem inside_initial (h : lev x < 2) :
    initial f x = 2/3*axisMean f := by
  simp [initial,extendAt,h]

theorem outside_initial (h : 2 ≤ lev x) : initial f x = 2/3*f x :=
  ite_eq_right (not_lt.mpr h)

theorem initial_cost (hf : Simple f) : series (edges 2) (initial f) ≤ series (edges 2) f := by
  have h₀ : series (edges 1) (initial f) = 0 := by
    unfold series
    refine sum_eq_zero fun e he => ?_
    obtain ⟨ht,hu⟩ := in_edges.mp he
    have hv := ht.lower
    rw [inside_initial (by omega),inside_initial (by omega),sub_self]
    norm_num
  have h₁ : series (radial 2) (initial f) = (2/3:ℝ)^2*variance 2 f (axisMean f) := by
    rw [series,variance,mul_sum]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨_,hu,hv⟩ := in_radial.mp he
    rw [inside_initial hv,outside_initial hu.ge,← mul_sub,mul_pow]
  have h₂ := rim_factor (m:=2) (f:=f) (z:=2/3) (g:=initial f) fun _ h => outside_initial h
  rw [split_square (by decide : 0 < 2),show 2-1=1 by rfl,h₀,h₁,h₂]
  linarith only [axis_energy hf]

theorem initial_lip (hf : Simple f) (hs : Slope f L) (hl : 0 ≤ L) (h : sep x y ≤ 1) :
    |initial f x-initial f y| ≤ (2/3+2)*L := by
  have h₁ {x y : Plane} (hx : 2 ≤ lev x) (hy : lev y < 2) (he : sep x y ≤ 1) :
      |initial f x-initial f y| ≤ (2/3+2)*L := by
    have hh : lev x ≤ sep x y + lev y := sep_tri x y _
    have ht := (axisMean_anchor hf).diff hs hl (x:=x) (by omega)
    rw [outside_initial hx,inside_initial hy,← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2/3)]
    push_cast at ht
    linarith
  rcases lt_or_ge (lev x) 2 with hx|hx <;> rcases lt_or_ge (lev y) 2 with hy|hy
  · rw [inside_initial hx,inside_initial hy,sub_self,abs_zero]
    positivity
  · rw [abs_sub_comm]
    exact h₁ hy hx (by rwa [sep_symm])
  · exact h₁ hx hy h
  rw [outside_initial hx,outside_initial hy,← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2/3)]
  linarith [near_cost hs hl h]

theorem ready_two : Ready 1 2 (2/3) := by
  have h₂ : Ratio (2/3) := ⟨2/3,by norm_num⟩
  refine ⟨h₂,by norm_num,by norm_num,initial,?_,?_⟩
  · intro g f a
    ext x
    simp only [initial,axisMean,extendAt,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,
      ← mul_sum]
    split <;> ring
  intro f L hf hs hl
  refine ⟨?_,fun x h => outside_initial h,?_,?_,
    fun _ _ h => initial_lip hf hs hl h,initial_cost hf⟩
  · intro x
    rcases lt_or_ge (lev x) 2 with h|h
    · rw [inside_initial h]
      exact h₂.mul (axisMean_anchor hf).rat
    rw [outside_initial h]
    exact h₂.mul (hf x)
  · intro x h
    rw [inside_initial (by omega),inside_initial (show lev (0:Plane)<2 by rw [lev,sep_self]; decide)]
  intro a b h x hx
  have he : 0 ≤ (2/3:ℝ) := by norm_num
  rcases lt_or_ge (lev x) 2 with hc|hc
  · rw [inside_initial hc]
    obtain ⟨h₁,h₂⟩ := (axisMean_anchor hf).inside _ _ h
    exact ⟨mul_le_mul_of_nonneg_left h₁ he,mul_le_mul_of_nonneg_left h₂ he⟩
  rw [outside_initial hc]
  exact ⟨mul_le_mul_of_nonneg_left (h _ hx).1 he,mul_le_mul_of_nonneg_left (h _ hx).2 he⟩

end QXY.Rings
