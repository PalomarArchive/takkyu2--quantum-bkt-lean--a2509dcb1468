module

public import QXY.ClockTube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform lower and relative upper bounds for all oscillator matrix elements in the tube. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {m n ν d : ℕ} {p : Settings} {v b : ℝ} {s : Script n d} {x : Site n}

theorem capOne (p : Settings) : baseAmp p 0 1 = 1-p.ξ/8 := by
  have he : amp 0 1 = 1 := by norm_num [amp,cap,spin]
  rw [baseAmp,he,max_eq_right (by linarith [p.xi_le])]

theorem lam_range (h : Stable p ν) (hm : 2*ν ≤ m) (hv : inBand p ν v)
    (hb : |b-v| ≤ rangeSize p) : 1-p.ξ/8 ≤ lam m ν b ∧ lam m ν b ≤ 1+p.ξ/8 := by
  have hν := h.pos
  have hr := range_pos p
  have hc : 2*(ν:ℝ) ≤ m := by exact_mod_cast hm
  unfold inBand at hv
  rw [abs_le] at hv hb
  have h₀ : 0 ≤ b := by linarith [h.band,h.thin]
  have h₁ : b ≤ (m:ℝ)+1 := by linarith [h.band,h.thin]
  have hs : lam m ν b ^ 2 = b/ν := by
    rw [lam,ite_eq_left h₁,mul_pow,inv_pow,Real.sq_sqrt hν.le,Real.sq_sqrt h₀,div_eq_inv_mul]
  have he : 1-p.ξ/8 ≤ lam m ν b ^ 2 ∧ lam m ν b ^ 2 ≤ 1+p.ξ/8 := by
    rw [hs,le_div_iff₀ hν,div_le_iff₀ hν]
    constructor <;> linarith [h.band,h.band_small]
  have hn := lam_nn m ν b
  constructor
  · by_contra! ht
    nlinarith [he.1,p.xi]
  by_contra! ht
  nlinarith [he.2,p.xi]

theorem amp_range (h : Stable p ν) (hm : 2*ν ≤ m) (hv : inBand p ν v)
    (hb : |b-v| ≤ rangeSize p) :
    baseAmp p 0 1 ≤ lam m ν b ∧ (1-p.ξ)*lam m ν b ≤ baseAmp p 0 1 := by
  obtain ⟨hl,hu⟩ := lam_range h hm hv hb
  rw [capOne]
  exact ⟨hl,(mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr p.xi_le)).trans
    (by nlinarith [p.xi])⟩

theorem terminal_factor (h : Stable p ν) (hm : 2*ν ≤ m) (hv : inBand p ν v)
    (ht : Tube p x s) (a b : Site n) :
    (if x = a then (1:ℝ)/2 else 1) * (if x = b then (1:ℝ)/2 else 1) ≤
      tipFactor m ν x (some (a,b)) (v + delta x s) := by
  have h₀ := ht.2
  rw [abs_le] at h₀
  have hl : 1/2 ≤ lam m ν (v + delta x s) :=
    le_trans (by linarith [p.xi_le] : (1:ℝ)/2 ≤ 1-p.ξ/8)
      (lam_range h hm hv (by rw [abs_le,rangeSize]; constructor <;>
        linarith [Nat.cast_nonneg (α:=ℝ) p.T])).1
  have hu : 1/2 ≤ lam m ν (v + delta x s + 1 - bit (x = a)) :=
    le_trans (by linarith [p.xi_le] : (1:ℝ)/2 ≤ 1-p.ξ/8)
      (lam_range h hm hv (by rw [abs_le,rangeSize]; constructor <;>
        linarith [Nat.cast_nonneg (α:=ℝ) p.T,bit_nn (x=a),bit_le (x=a)])).1
  rw [tipFactor]
  exact mul_le_mul (by split; exact hl; exact le_rfl) (by split; exact hu; exact le_rfl)
    (by split <;> norm_num) (by split; exact lam_nn ..; exact zero_le_one)

theorem trail_lower (h : Stable p ν) (hm : 2*ν ≤ m) (hv : inBand p ν v)
    (ht : Tube p x s) (a : Arc n) :
    offer p 0 x 1 a (s a) ≤ hopTrail m ν x s v a (s a) := by
  by_cases ha : hit x a
  · rw [offer,ite_eq_left ha]
    refine (mul_le_of_le_one_right (pow_nonneg (base_nn ..) _) ?_).trans ?_
    · exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using thin_le p.covered (s a)⟩
    rw [← Fintype.card_fin (s a).1,← card_univ,← prod_const]
    refine prod_le_prod₀ (fun _ _ => base_nn ..) fun i _ => ?_
    rw [hopValue,ite_eq_left ha]
    exact (amp_range h hm hv (tube_hop ht v a (s a) i)).1
  simp [offer,hopTrail,hopValue,ha]

theorem trail_upper (h : Stable p ν) (hm : 2*ν ≤ m) (hv : inBand p ν v)
    (hf : Few p.K x s) (a : Arc n) (ha : hit x a) :
    (1-p.ξ)^(p.K+1) * hopTrail m ν x s v a (s a) ≤ offer p 0 x 1 a (s a) := by
  have hc := hf a ha
  have hx := sub_nonneg.mpr p.xi_le
  have hh : (1-p.ξ)^(s a).1 * hopTrail m ν x s v a (s a) ≤ baseAmp p 0 1 ^ (s a).1 := by
    have he (b : ℝ) : b^(s a).1 = ∏ _ : Fin (s a).1, b := by simp
    rw [he,he,hopTrail,← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => mul_nonneg hx (hop_nn ..)) fun i _ => ?_
    rw [hopValue,ite_eq_left ha]
    exact (amp_range h hm hv (tube_hop (few_tube p hf) v a (s a) i)).2
  rw [offer,ite_eq_left ha]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx
    (sub_le_self _ p.xi.le) (Nat.succ_le_succ hc)) (trail_nn ..))
  rw [pow_succ,mul_right_comm]
  exact mul_le_mul hh (thin_large p hc) hx (pow_nonneg (base_nn ..) _)

end QXY.Bose
