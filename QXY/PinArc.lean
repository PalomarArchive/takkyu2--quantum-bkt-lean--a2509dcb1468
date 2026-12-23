module

public import QXY.PinSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Attaching a bond earns the squared coherent spin. Nearby retained bonds are charged only for their amplitude loss. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}
  {c : ℝ} {A : Op m n}

def arcDebit (K : Mixer (State m n)) (A : Op m n) (c : ℝ) (H J : Op m n) :=
  (exp (c • A)*(K.input*H)).trace - (exp (c • A)*K.pull J).trace

theorem ledger (K : Mixer (State m n)) (A : Op m n) (c : ℝ)
    (H J : Arc n → Op m n) :
    K.loss A (∑ a, J a) c = ∑ a, arcDebit K A c (H a) (J a) +
      ((exp (c • A)*(K.input*A)).trace - (exp (c • A)*(K.input*(∑ a, H a))).trace) := by
  simp only [Mixer.loss,arcDebit,Mixer.pull_sum,Finset.mul_sum,trace_sum,sum_sub_distrib]
  ring

theorem collect (K : Mixer (State m n)) (c : ℝ) (H J : Arc n → Op m n)
    (ha : A = ∑ a, H a) :
    K.loss A (∑ a, J a) c = ∑ a, arcDebit K A c (H a) (J a) := by
  rw [ledger K A c H J,← ha,sub_self,add_zero]

def paid (T : Finset (Site n)) (a : Arc n) (b : ℝ) :=
  if a ∈ incident T then b else 0

theorem paid_sum (h : Sparse S) (b : ℝ) : ∑ a, paid S a b = (8*S.card:ℝ)*b := by
  rw [← sum_subset (subset_univ (incident S)) (fun a _ ha => by simp [paid,ha])]
  simp only [paid,sum_ite_mem,
    inter_self,sum_const,sparse_card h,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]

theorem paid_le (V : Finset (Site n)) {b : ℝ} (hb : 0 ≤ b) :
    ∑ a, paid V a b ≤ (8*V.card:ℝ)*b := by
  simp only [paid,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast incident_card V) hb

theorem pin_weight (ha : PositiveEntries A) (hc : 0 ≤ c) (V : Finset (Site n)) :
    (exp (c • A)).trace ≤ (fixed m V).weight A c := by
  simpa only [mul_one,Mixer.weight] using
    nonnegative_trace (ha.smul hc).heat (fixed_diag (m:=m) V)

theorem pin_price (r : Rates m) (hs : A.IsSymm) (ha : PositiveEntries A)
    (hc : 0 ≤ c) (a : Arc n) (V : Finset (Site n)) :
    arcDebit (fixed m V) A c (hop m a) (hop m a) ≤
      (r.scale^2-1)*cap m^2*(fixed m V).weight A c := by
  have he := nonnegative_trace (ha.smul hc).heat (pin_rate r a V)
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at he
  have hu := (fixed m V).safe (pair_bound m (dst a) (src a)) (hs.smul c)
  change (exp _ * (fixed m V).pull (hop m a)).trace ≤ _ at hu
  rw [arcDebit,Mixer.weight]
  linarith only [he,mul_le_mul_of_nonneg_left hu r.cost_nn]

theorem pin_line (r : Rates m) (hs : A.IsSymm) (ha : PositiveEntries A)
    (hc : 0 ≤ c) (a : Arc n) (S : Finset (Site n)) :
    let K := fixed m (halo S)
    arcDebit K A c (live S m a) (hop m a) ≤
      paid (halo S) a ((r.scale^2-1)*cap m^2*K.weight A c) -
      paid S a (spin m^2*K.weight A c) := by
  have hp := ((ha.smul hc).heat.mul (fixed m (halo S)).input_nn).trace
  have hh := r.cost_nn
  dsimp only
  by_cases h : a ∈ incident S
  · obtain ⟨hl,hr⟩ := halo_ends h
    have hu := touch_iff.mpr (Or.inl hl : src a ∈ halo S ∨ dst a ∈ halo S)
    rw [arcDebit,live,ite_eq_left h,pin_both hl hr,paid,paid,ite_eq_left hu,ite_eq_left h,
      mul_zero,mul_zero,trace_zero,Matrix.mul_smul,trace_smul,smul_eq_mul,Mixer.weight]
    linarith only [mul_nonneg (mul_nonneg hh (sq_nonneg (cap m))) hp]
  rw [live,ite_eq_right h,paid,paid,ite_eq_right h,sub_zero]
  split
  · exact pin_price r hs ha hc a _
  next hv => rw [arcDebit,pin_trivial hv,sub_self]

end QXY.Polar
