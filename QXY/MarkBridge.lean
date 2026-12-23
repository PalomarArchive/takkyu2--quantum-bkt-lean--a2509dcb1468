module

public import QXY.Permission
public import QXY.StaggerError
public import QXY.SpotSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The superposition of four short clocks stays in a certified strip whenever its quota is positive. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse QXY.Polar
variable {m n d : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}

variable {s t : Frame n d}

variable {u : Event (TypeArc n)}

theorem time_range (hu : u ∈ events s) : 0 ≤ u.time ∧ u.time < 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact ⟨stamp_nn ..,stamp_lt ..⟩

def flowError (s : Frame n d) (u : Event (TypeArc n)) (a : Arc n) (k : Tint) :=
  (earlier (a,k) (s (a,k)) u:ℝ) - (s (a,k)).1*u.time

def night (s : Frame n d) (u : Event (TypeArc n)) (a : Arc n) :=
  ∑ k ∈ univ.erase clear, flowError s u a k

theorem dark_error (s : Frame n d) (u : Event (TypeArc n)) (a : Arc n) :
    -(darkAt s a:ℝ)*u.time ≤ night s u a ∧
      night s u a ≤ darkAt s a*(1-u.time) := by
  have hl := sum_le_sum (s:=univ.erase clear) (f:=fun k => (0:ℝ))
    fun k _ => Nat.cast_nonneg (α:=ℝ) (earlier (a,k) (s (a,k)) u)
  have hr := sum_le_sum (s:=univ.erase clear) (f:=fun k => (earlier (a,k) (s (a,k)) u:ℝ))
    (g:=fun k => ((s (a,k)).1:ℝ)) fun k _ => by exact_mod_cast earlier_le (a,k) (s (a,k)) u
  rw [sum_const_zero] at hl
  simp only [night,flowError,darkAt,sum_sub_distrib,← sum_mul,Nat.cast_sum]
  constructor <;> linarith only [hl,hr]

theorem half_error (h : quota σ τ x s ≠ 0) (hu : u ∈ events s) (b : Bool) :
    -slack σ τ x*u.time ≤ ∑ a ∈ half x b, night s u a ∧
    ∑ a ∈ half x b, night s u a ≤ slack σ τ x*(1-u.time) := by
  have hd : guarded σ τ x s := by
    by_contra he
    exact h (by rw [quota,bit_false he,zero_mul])
  have hh := hd b
  unfold unlit at hh
  rw [Nat.cast_sum] at hh
  have hl := sum_le_sum (s:=half x b) fun a _ => (dark_error s u a).1
  have hr := sum_le_sum (s:=half x b) fun a _ => (dark_error s u a).2
  simp only [← sum_mul,sum_neg_distrib] at hl hr
  obtain ⟨ht,hv⟩ := time_range hu
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right hh ht]
  linarith only [hr,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hv.le)]

theorem clear_error (h : quota σ τ x s ≠ 0) (hu : u ∈ events s) :
    |∑ a, jump x a*flowError s u a clear| ≤ 172 := by
  have hv : half x false = (half x true).image rev := by
    ext a
    simp only [half,mem_filter,mem_univ,true_and,mem_image,Bool.false_eq_true,ite_false,ite_true]
    exact ⟨fun ha => ⟨rev a,by simpa,rev_rev a⟩,by rintro ⟨a,ha,rfl⟩; simpa⟩
  rw [jump_split,hv,sum_image (Function.Involutive.injective rev_rev).injOn,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b := ∑ _a ∈ half x true, (43:ℝ)) ?_
    (by rw [sum_const,half_card,nsmul_eq_mul]; norm_num))
  refine sum_le_sum fun a ha => ?_
  have h₁ := pass_count h _ (half_hit ha)
  have h₂ := pass_count h (rev a) (half_hit (b:=false) (by rw [hv]; exact mem_image_of_mem _ ha))
  obtain ⟨ht,he⟩ := time_range hu
  obtain ⟨ha',hb⟩ := offer_pair a h₁ h₂
  have hh := stencil_active (s:=tone s clear (rev a))
    (fun hz => h₂ (by rw [bid,hz,zero_mul]))
  exact pair_error ha' hh hb (a,clear) (rev a,clear) ht he

theorem previous_error (h : quota σ τ x s ≠ 0) (hu : u ∈ events s) :
    |previous Prod.fst x s u - changeAt Prod.fst x s * u.time| ≤
      172+slack σ τ x := by
  have he : |∑ a, jump x a * (∑ k, flowError s u a k)| ≤ 172+slack σ τ x := by
    have hv : |∑ a, jump x a*night s u a| ≤ slack σ τ x := by
      rw [jump_split,abs_le]
      constructor <;> linarith [half_error h hu true,half_error h hu false]
    have he (a : Arc n) : ∑ k, flowError s u a k = flowError s u a clear+night s u a :=
      (add_sum_erase _ _ (mem_univ clear)).symm
    simp_rw [he,mul_add,sum_add_distrib]
    exact (abs_add_le ..).trans (add_le_add (clear_error h hu) hv)
  rw [previous,changeAt,sum_mul,← sum_sub_distrib,Fintype.sum_prod_type]
  simpa only [flowError,mul_sum,mul_sub,mul_assoc] using he

theorem reach_linear (σ τ : State m n) (x : Site n) {r : ℝ} (ht : 0 ≤ r) (hu : r ≤ 1) :
    |((σ x).val:ℝ) + ((τ x).val - ((σ x).val:ℝ))*r - spin m| ≤ reach σ τ x := by
  have h₀ : |mz (σ x)| ≤ reach σ τ x := le_max_left ..
  have h₁ : |mz (τ x)| ≤ reach σ τ x := le_max_right ..
  rw [abs_le] at h₀ h₁ ⊢
  unfold mz at h₀ h₁
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₀.1 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right h₁.1 ht]
  linarith only [mul_le_mul_of_nonneg_right h₀.2 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right h₁.2 ht]

theorem licensed (hm : Tall m) (hs : Separate s) (hb : balanced σ τ s)
    (hx : InsideMeter σ τ x) (hq : quota σ τ x s ≠ 0) :
    (rowAt σ τ x).mean (phase σ τ x) (spot x s) ≤ (phase σ τ x).weight (spot x s) := by
  have hn := hx.box hm
  rw [Exposure.mean_eq hn]
  refine (rowAt σ τ x).check.all hn (incident_chronology Prod.fst hs σ τ x)
    hx.middle (hm.mesh σ τ x) (hx.ends Prod.fst hs (hb x)) ?_
  intro w hw
  have hl : |(phase σ τ x).atHop w (spot x s)| ≤ 78/100 := by
    obtain ⟨hw',hh⟩ := mem_filter.mp hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw'
    rw [spot,phase_hop Prod.fst hs hu hh (hb x),abs_div,abs_of_pos (cap_pos _),
      div_le_iff₀ (cap_pos _)]
    have he := previous_error hq hu
    have ht := reach_linear σ τ x (time_range hu).1 (time_range hu).2.le
    rw [← hb x,add_sub_cancel_left] at ht
    unfold slack at he
    rw [abs_le] at he ht ⊢
    constructor <;> linarith [bit_le (x = src u.label.1),bit_nn (x = src u.label.1),
      show cap m = spin m+1/2 by rfl]
  have he := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at he
  linarith

end QXY.Mark
