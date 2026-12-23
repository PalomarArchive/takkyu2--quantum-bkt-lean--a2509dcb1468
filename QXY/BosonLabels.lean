module

public import QXY.Solid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The residual label is rare unless the initial occupation or a nearby clock is exceptional. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {n m ν d : ℕ} {p : Settings} {s r : Script n d} {x : Site n}
  {σ τ : State m n} {q : Shot n}

def residual (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n) (x : Site n) (s : Script n d) :=
  if touches x q then 0 else
    max 0 (visits m ν p.t x s (σ x).val 1 none - solid p ν σ τ x s)

theorem residual_nn (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n)
    (x : Site n) (s : Script n d) : 0 ≤ residual p ν σ τ q x s := by
  rw [residual]
  split
  · exact le_rfl
  exact le_max_left ..

theorem residual_agree (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n)
    (h : Agree x s r) : residual p ν σ τ q x s = residual p ν σ τ q x r := by
  rw [residual,residual,visit_agree _ _ _ _ _ h,solid_agree _ _ _ _ h]

theorem site_split (h : Stable p ν) (hm : 2*ν ≤ m) (hb : balanced σ τ q s)
    (hx : ¬ touches x q) :
    residual p ν σ τ q x s + solid p ν σ τ x s = visits m ν p.t x s (σ x).val 1 q := by
  have hl := solid_le h hm hb x
  rw [discount_away hx,one_mul,visits_away hx] at hl
  rw [residual,ite_eq_right hx,max_eq_right (sub_nonneg.mpr hl),sub_add_cancel,visits_away hx]

theorem site_under (h : Stable p ν) (hm : 2*ν ≤ m) (hb : balanced σ τ q s)
    (x : Site n) : discount x q * (residual p ν σ τ q x s + solid p ν σ τ x s) ≤
      visits m ν p.t x s (σ x).val 1 q := by
  by_cases hx : touches x q
  · rw [residual,ite_eq_left hx,zero_add]
    exact solid_le h hm hb _
  rw [discount_away hx,one_mul,site_split h hm hb hx]

def typical (p : Settings) (ν : ℕ) (σ : State m n) (s : Script n d) (x : Site n) :=
  inBand p ν (σ x).val ∧ Few p.K x s

theorem typical_ok (ht : typical p ν σ s x) (hb : balanced σ τ none s) :
    usable p ν σ τ x := by
  have he := hb x
  rw [kick,add_zero] at he
  refine ⟨ht.1,?_⟩
  rw [← he,add_sub_cancel_left]
  exact ht.2.delta_le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast p.order) (by norm_num))

def retained (p : Settings) (x : Site n) := ((1-p.ξ)^(p.K+1))^(near x).card

theorem retained_nn (p : Settings) (x : Site n) : 0 ≤ retained p x :=
  pow_nonneg (pow_nonneg (sub_nonneg.mpr p.xi_le) _) _

theorem retained_le (h : Stable p ν) (x : Site n) : 1-tiny ≤ retained p x * (1-p.ξ) := by
  rw [retained,← pow_mul,← pow_succ,sub_eq_add_neg 1 p.ξ]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith [p.xi_le]) _)
  have hh : ((near x).card:ℝ) ≤ 8 := by exact_mod_cast near_card x
  push_cast
  have ht : 0 ≤ ((p.K:ℝ)+1)*p.ξ := mul_nonneg (by positivity) p.xi.le
  linarith [mul_le_mul_of_nonneg_right hh ht,h.ample.1]

theorem retained_flight (h : Stable p ν) (hm : 2*ν ≤ m) (ht : typical p ν σ s x) :
    retained p x * flight m ν x s (σ x).val ≤ ∏ a, offer p 0 x 1 a (s a) := by
  have ha (a : Arc n) (_ : a ∈ univ) (hx : a ∉ near x) :
      hopTrail m ν x s (σ x).val a (s a) = 1 := by
    simp [hopTrail,hopValue,mt mem_near.mpr hx]
  have hb (a : Arc n) (_ : a ∈ univ) (hx : a ∉ near x) :
      offer p 0 x 1 a (s a) = 1 := by simp [offer,mt mem_near.mpr hx]
  rw [retained,flight,← prod_subset (subset_univ (near x)) ha,
    ← prod_subset (subset_univ (near x)) hb,← prod_const,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => mul_nonneg
    (pow_nonneg (sub_nonneg.mpr p.xi_le) _) (trail_nn ..)) fun a ha' =>
    trail_upper h hm ht.1 ht.2 a (mem_near.mp ha')

theorem good_fraction (h : Stable p ν) (hm : 2*ν ≤ m) (hb : balanced σ τ none s)
    (ht : typical p ν σ s x) :
    (1-tiny) * visits m ν p.t x s (σ x).val 1 none ≤ solid p ν σ τ x s := by
  refine (mul_le_mul_of_nonneg_right (retained_le h x) (visits_nn p.positive.le ..)).trans ?_
  rw [solid,bit_true (typical_ok ht hb),one_mul,visits,adjusted,tipFactor,mul_one,
    mul_mul_mul_comm,mul_comm (minimumStay ..)]
  exact mul_le_mul (retained_flight h hm ht) (stay_close h _ ht.1 ht.2)
    (mul_nonneg (sub_nonneg.mpr p.xi_le) (residence_nn p.positive.le ..))
    (prod_nonneg fun _ _ => offer_nn ..)

theorem residual_fraction (h : Stable p ν) (hm : 2*ν ≤ m) (hb : balanced σ τ none s)
    (ht : typical p ν σ s x) :
    residual p ν σ τ none x s ≤ tiny * visits m ν p.t x s (σ x).val 1 none := by
  linarith [site_split h hm hb (x:=x) (by simp [touches]),good_fraction h hm hb ht]

end QXY.Bose
