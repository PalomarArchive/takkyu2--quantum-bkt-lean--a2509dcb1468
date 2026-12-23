module

public import QXY.BandEnergy
public import QXY.PressureTrial
public import QXY.Deflate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A trial product state gives a lower pressure estimate independent of the volume. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix

variable {m n : ℕ} {p : Settings} {c : ℝ}

def trial (m n : ℕ) : Op m n := tensor fun _ => flat (band m)

theorem trial_sym (m n : ℕ) : (trial m n).IsSymm := by
  rw [IsSymm,trial,tensor_transpose,(flat_sym _).eq]

theorem trial_idem (m n : ℕ) : trial m n * trial m n = trial m n := by
  rw [trial,tensor_mul,flat_idem (band_nonempty m)]

theorem trial_trace (m n : ℕ) : (trial m n).trace = 1 := by
  simp only [trial,tensor_trace,flat_trace (band_nonempty _),prod_const_one]

theorem trial_bound (m n : ℕ) : Bound (trial m n) 1 := by
  have h := flat_bound (band_nonempty m)
  have h₁ (σ : State m n) : (∑ τ, trial m n σ τ) ≤ 1 := by
    have he : (∑ τ, trial m n σ τ) = ∏ x, ∑ i, flat (band m) (σ x) i :=
      (Fintype.prod_sum (fun x i => flat (band m) (σ x) i)).symm
    rw [he]
    exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => h.1 _ _) fun _ _ => h.2.1 _
  refine ⟨fun σ τ => prod_nonneg fun x _ => h.1 (σ x) (τ x),h₁,fun σ => ?_⟩
  change (∑ τ, (trial m n)ᵀ σ τ) ≤ _
  rw [(trial_sym ..).eq]
  exact h₁ σ

theorem trial_hop (m : ℕ) (a : Arc n) :
    (hop m a * trial m n).trace = (flat (band m) * plus m).trace ^ 2 := by
  rw [trace_mul_comm,trial,hop_tensor,tensor_mul,tensor_trace]
  let L := (flat (band m) * plus m).trace
  have he (x : Site n) : (flat (band m) * localHop m x a).trace =
      (if src a = x then L else 1) * (if dst a = x then L else 1) := by
    by_cases hs : x = src a
    · subst x; rw [local_src,reverse_energy,ite_eq_left rfl,ite_eq_right (src_ne_dst a).symm,mul_one]
    by_cases hd : x = dst a
    · subst x; rw [local_dst,ite_eq_right (src_ne_dst a),ite_eq_left rfl,one_mul]
    rw [local_away m x a hd hs,mul_one,flat_trace (band_nonempty _),
      ite_eq_right (Ne.symm hs),ite_eq_right (Ne.symm hd),one_mul]
  simp only [he,prod_mul_distrib,Fintype.prod_ite_eq,L,sq]

theorem trial_lower (h : Large p m) (hc : 0 ≤ c) (n : ℕ) :
    15/4 * c * cap m^2 * vol n ≤ (kinetic m n c * trial m n).trace := by
  rw [kinetic_eq,Matrix.smul_mul,trace_smul,smul_eq_mul,Finset.sum_mul,trace_sum]
  simp only [trial_hop,sum_const,card_univ,nsmul_eq_mul,arc_count]
  have hp := cap_pos m
  have hv := vol_pos n
  have he := pow_le_pow_left₀ (by positivity) (band_energy h) 2
  have hg := mul_le_mul_of_nonneg_right he (show 0 ≤ 4*c*vol n by positivity)
  linarith [show 0 ≤ c * cap m^2 * vol n by positivity]

theorem pressure_floor (h : Large p m) (hc : 0 ≤ c) (n : ℕ) :
    Real.exp (15/4 * c * cap m^2 * vol n) ≤ part m n c :=
  variational (gen_symm _ (fun _ => rfl)) (trial_sym ..) (trial_idem ..)
    (trial_trace ..) (trial_bound ..) (trial_lower h hc n)

end QXY.Ray
