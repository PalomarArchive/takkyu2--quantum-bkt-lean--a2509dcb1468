module

public import QXY.SmallShield
public import QXY.StarReady
public import QXY.InnerReady
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the local correction. The boundary values are unchanged. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def onset (r h : ℕ) : ℝ :=
  if r = 1 then
    if 3 ≤ h then reserve (173/200) * 7^3 else 5
  else if 5 ≤ r ∧ 2*r ≤ h then 465/1000 * (2*r+1:ℝ)^3 else (2*r+1:ℝ)^3

structure Cap (r h : ℕ) (w : ℝ) : Prop where
  inner : 1 ≤ r
  outer : r < h
  gain : 1 ≤ w
  test : onset r h ≤ reserve w * (2*h+1:ℝ)^3

theorem Cap.ready (hc : Cap r h w) : ∃ z, Ready r h z ∧ 1 ≤ w*z := by
  have hr := hc.inner
  have hh := hc.outer
  suffices ∃ z, Ready r h z ∧ reserve z*(2*h+1:ℝ)^3 ≤ onset r h by
    obtain ⟨z,hz,hu⟩ := this
    have hp := hu.trans hc.test
    exact ⟨z,hz,reserve_ratio hz.2.1 hc.gain (le_of_mul_le_mul_right hp (by positivity))⟩
  rcases hr.eq_or_lt with he|he
  · subst r
    by_cases ht : 3 ≤ h
    · obtain ⟨z,hz,hu⟩ := polished_ready.grow (h:=h) (by decide) (by decide) ht
      exact ⟨z,hz,hu.trans (by norm_num [onset,ht])⟩
    obtain ⟨z,hz,hu⟩ := ready_two.grow (h:=h) le_rfl (by decide) (by omega)
    exact ⟨z,hz,hu.trans (by norm_num [onset,reserve,ht])⟩
  by_cases ht : 5 ≤ r ∧ 2*r ≤ h
  · obtain ⟨w,hw,hp⟩ := inner_ready ht.1
    obtain ⟨z,hz,hu⟩ := hw.grow (h:=h) (by omega) (by omega) ht.2
    exact ⟨z,hz,hu.trans (hp.trans (by rw [onset,ite_eq_right he.ne',ite_eq_left ht]))⟩
  obtain ⟨z,hz,hu⟩ := (Ready.first r).grow (h:=h) he le_rfl hh.le
  exact ⟨z,hz,hu.trans (by simp [reserve,onset,he.ne',ht])⟩

structure Repair (r h : ℕ) (w L : ℝ) (f g : Plane → ℝ) : Prop where
  grid : Simple g
  rim : ∀ x, h ≤ lev x → g x = f x
  level : ∀ x, lev x ≤ r → g x = g 0
  preserve : ∀ c, (∀ x, lev x ≤ h → f x = c) → ∀ x, lev x ≤ h → g x = c
  slope : ∀ x y, sep x y ≤ 1 → |g x - g y| ≤ (1+2*w)*L
  cost : series (edges h) g ≤ w^2 * series (edges h) f

theorem Cap.repair (hc : Cap r h w) :
    ∃ U, Straight U ∧ ∀ {f : Sheet} {L : ℝ}, Simple f → Slope f L → 0 ≤ L →
       Repair r h w L f (U f) := by
  obtain ⟨z,⟨hz,hp,_,U,hu,hg⟩,hw⟩ := hc.ready
  have he : 0 < z := hp.lt_of_ne (by rintro rfl; norm_num at hw)
  refine ⟨fun f x => U f x/z,?_,?_⟩
  · intro g f a
    ext x
    simp only [hu g f a,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  intro f L hf hs hl
  change Repair r h w L f (fun x => U f x/z)
  have hg := hg hf hs hl
  refine ⟨fun x => (hg.grid x).div hz,?_,?_,?_,?_,?_⟩
  · intro x h
    rw [hg.rim x h,mul_div_cancel_left₀ _ he.ne']
  · intro x h
    simp only [hg.level _ h]
  · intro c hv x hx
    have hu : Between _ f c c := fun y hy => ⟨(hv y hy).ge,(hv y hy).le⟩
    have ht := hg.range _ _ hu x hx
    exact (div_eq_iff he.ne').mpr ((ht.2.antisymm ht.1).trans (mul_comm ..))
  · intro x y hy
    rw [← sub_div,abs_div,abs_of_pos he,div_le_iff₀ he]
    exact (hg.slope _ _ hy).trans (by linarith only [mul_le_mul_of_nonneg_right hw hl])
  simp only [series,← sub_div,div_pow,← sum_div]
  apply (div_le_iff₀ (by positivity : 0 < z^2)).mpr
  refine hg.cost.trans ?_
  rw [mul_right_comm _ _ (z^2),← mul_pow]
  exact le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (one_le_pow₀ hw)

end QXY.Rings
