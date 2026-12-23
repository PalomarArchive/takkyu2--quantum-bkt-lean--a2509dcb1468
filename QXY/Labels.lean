module

public import QXY.ApproxSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive splitting into a separable term and a residual term at each site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m n d : ℕ} {x : Site n} {s t : Script n d} {p : Settings} {σ τ : State m n}

def Eligible (p : Settings) (σ τ : State m n) (x : Site n) :=
  Central m (σ x).val ∧ |((τ x).val:ℝ) - (σ x).val| ≤ 8*(p.T:ℝ)

def good (p : Settings) (σ τ : State m n) (x : Site n) (s : Script n d) :=
  bit (Eligible p σ τ x) * ∏ a, offer p m x (σ x).val a (s a)

def bad (p : Settings) (σ τ : State m n) (x : Site n) (s : Script n d) :=
  max 0 (path m x s (σ x).val - good p σ τ x s)

theorem good_nn (p : Settings) (σ τ : State m n) (x : Site n) (s : Script n d) :
    0 ≤ good p σ τ x s :=
  mul_nonneg (bit_nn _) (prod_nonneg fun _ _ => offer_nn ..)

theorem bad_nn (p : Settings) (σ τ : State m n) (x : Site n) (s : Script n d) :
    0 ≤ bad p σ τ x s := le_max_left ..

theorem bad_le (p : Settings) (σ τ : State m n) (x : Site n) (s : Script n d) :
    bad p σ τ x s ≤ path m x s (σ x).val :=
  max_le (path_nn ..) (sub_le_self _ (good_nn ..))

theorem bad_congr (p : Settings) (σ τ : State m n) (h : Agree x s t) :
    bad p σ τ x s = bad p σ τ x t := by
  have he (a : Arc n) : offer p m x (σ x).val a (s a) = offer p m x (σ x).val a (t a) := by
    by_cases ha : hit x a
    · rw [h a ha]
    simp [offer,ha]
  simp only [bad,path_congr _ _ h,good,he]

theorem fits_delta (h : Fits σ τ s) (x : Site n) :
    delta x s = ((τ x).val:ℝ) - (σ x).val := by linarith [h x]

theorem good_le (hl : Large p m) (h : Fits σ τ s) (x : Site n) :
    good p σ τ x s ≤ path m x s (σ x).val := by
  by_cases he : good p σ τ x s = 0
  · rw [he]; exact path_nn ..
  have hg : Eligible p σ τ x := by
    by_contra hf
    exact he (by rw [good,bit_false hf,zero_mul])
  have ht : Straight p.T x s := by
    intro a ha
    apply thin_active (ε := p.ε)
    by_contra hz
    apply he
    rw [good,prod_eq_zero (mem_univ a) (by rw [offer,ite_eq_left ha,hz,Real.sqrt_zero,mul_zero]),
      mul_zero]
  rw [good,bit_true hg,one_mul]
  exact prod_le_prod₀ (fun _ _ => offer_nn ..) fun a _ =>
    offer_lower hg.1 hl ht ((congrArg abs (fits_delta h x)).le.trans hg.2) a

theorem split_site (hl : Large p m) (h : Fits σ τ s) (x : Site n) :
    bad p σ τ x s + good p σ τ x s = path m x s (σ x).val := by
  rw [bad,max_eq_right (sub_nonneg.mpr (good_le hl h x)),sub_add_cancel]

theorem shrink (p : Settings) (x : Site n) :
    1-tiny ≤ ((1-p.ξ)^(p.K+1))^(near x).card := by
  rw [← pow_mul,sub_eq_add_neg 1 p.ξ]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith [p.xi_le]) _)
  have hh : ((near x).card:ℝ) ≤ 8 := by exact_mod_cast near_card x
  push_cast
  have ht : 0 ≤ ((p.K:ℝ)+1)*p.ξ := mul_nonneg (by positivity) p.xi.le
  linarith [mul_le_mul_of_nonneg_right hh ht,p.cost]

theorem good_typical (hl : Large p m) (h : Fits σ τ s) (hc : Central m (σ x).val)
    (hf : Few p.K x s) :
    (1-tiny) * path m x s (σ x).val ≤ good p σ τ x s := by
  have he : Eligible p σ τ x := by
    refine ⟨hc,?_⟩
    rw [← fits_delta h x]
    exact hf.delta_le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast p.order) (by norm_num))
  have ha (a : Arc n) (_ : a ∈ univ) (hx : a ∉ near x) :
      atSlot m x s (σ x).val a (s a) = 1 := by simp [atSlot,unitAt,mt mem_near.mpr hx]
  have hb (a : Arc n) (_ : a ∈ univ) (hx : a ∉ near x) :
      offer p m x (σ x).val a (s a) = 1 := by simp [offer,mt mem_near.mpr hx]
  refine (mul_le_mul_of_nonneg_right (shrink p x) (path_nn ..)).trans ?_
  rw [good,bit_true he,one_mul,path,← prod_subset (subset_univ (near x)) ha,
    ← prod_subset (subset_univ (near x)) hb,← prod_const,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => mul_nonneg
    (pow_nonneg (sub_nonneg.mpr p.xi_le) _) (atSlot_nn ..)) ?_
  exact fun a h' => offer_upper hc hl hf a (mem_near.mp h')

theorem bad_typical (hl : Large p m) (h : Fits σ τ s) (hc : Central m (σ x).val)
    (hf : Few p.K x s) :
    bad p σ τ x s ≤ tiny * path m x s (σ x).val := by
  linarith [split_site hl h x,good_typical hl h hc hf]

end QXY.Ray
