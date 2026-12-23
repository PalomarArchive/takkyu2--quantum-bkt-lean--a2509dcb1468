module

public import QXY.Interior
public import QXY.Corridor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lower local weight with a controlled relative error on typical clocks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m n d : ℕ} {x : Site n} {s : Script n d} {p : Settings} {v : ℝ}

def offer (p : Settings) (m : ℕ) (x : Site n) (v : ℝ) (a : Arc n) (r : Slot d) :=
  if hit x a then baseAmp p m v ^ r.1 * Real.sqrt (thin p.ε p.T r) else 1

theorem offer_nn (p : Settings) (m : ℕ) (x : Site n) (v : ℝ) (a : Arc n) (r : Slot d) :
    0 ≤ offer p m x v a r := by
  unfold offer
  split
  · exact mul_nonneg (pow_nonneg (base_nn ..) _) (Real.sqrt_nonneg _)
  exact zero_le_one

theorem offer_le (p : Settings) (m : ℕ) (x : Site n) (v : ℝ) (a : Arc n) (r : Slot d) :
    offer p m x v a r ≤ 1 := by
  unfold offer
  split
  · refine (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (pow_le_one₀ (base_nn ..) (base_le ..))).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using thin_le p.covered r⟩
  exact le_rfl

theorem offer_lower (h : Central m v) (hl : Large p m) (ht : Straight p.T x s)
    (hd : |delta x s| ≤ 8*(p.T:ℝ)) (a : Arc n) :
    offer p m x v a (s a) ≤ atSlot m x s v a (s a) := by
  by_cases ha : hit x a
  · rw [offer,ite_eq_left ha]
    refine (mul_le_of_le_one_right (pow_nonneg (base_nn ..) _) ?_).trans ?_
    · exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using thin_le p.covered (s a)⟩
    rw [← Fintype.card_fin (s a).1,← card_univ,← prod_const]
    refine prod_le_prod₀ (fun _ _ => base_nn ..) fun i _ => ?_
    rw [unitAt,ite_eq_left ha]
    exact (amplitude_sandwich h hl (level_dist ht hd a i v)).1
  simp [offer,atSlot,unitAt,ha]

theorem thin_large (p : Settings) {r : Slot d} (h : r.1 ≤ p.K) :
    1-p.ξ ≤ Real.sqrt (thin p.ε p.T r) := by
  have ht := thin_le p.covered r
  have hb : 1-p.ξ ≤ thin p.ε p.T r := by
    rw [thin_small (h.trans p.order),penalty]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (show (r.1:ℝ) ≤ p.K by exact_mod_cast h) 2) p.covered.1
    linarith [p.low, Real.add_one_le_exp (-p.ε*(r.1:ℝ)^2)]
  exact hb.trans (Real.le_sqrt_of_sq_le (by nlinarith [thin_nn p.ε p.T r]))

theorem offer_upper (h : Central m v) (hl : Large p m) (hf : Few p.K x s)
    (a : Arc n) (ha : hit x a) :
    (1-p.ξ)^(p.K+1) * atSlot m x s v a (s a) ≤ offer p m x v a (s a) := by
  have hc := hf a ha
  have hw := hf.straight p.order
  have hd := hf.delta_le.trans (mul_le_mul_of_nonneg_left
    (show (p.K:ℝ) ≤ p.T by exact_mod_cast p.order) (by norm_num))
  have hx := sub_nonneg.mpr p.xi_le
  have hh : (1-p.ξ)^(s a).1 * atSlot m x s v a (s a) ≤ baseAmp p m v ^ (s a).1 := by
    have he (b : ℝ) : b^(s a).1 = ∏ _ : Fin (s a).1, b := by simp
    rw [he,he,atSlot,← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => mul_nonneg hx (unit_nn ..)) fun i _ => ?_
    rw [unitAt,ite_eq_left ha]
    exact (amplitude_sandwich h hl (level_dist hw hd a i v)).2
  rw [offer,ite_eq_left ha]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx
    (sub_le_self _ p.xi.le) (Nat.succ_le_succ hc)) (atSlot_nn ..))
  rw [pow_succ,mul_right_comm]
  exact mul_le_mul hh (thin_large p hc) hx (pow_nonneg (base_nn ..) _)

end QXY.Ray
