module

public import QXY.Lanes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian thinning realized by a positive schedule factor at every grid spacing. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {d k T : ℕ} {ε t : ℝ}

def Covered (ε : ℝ) (T : ℕ) := 0 ≤ ε ∧ ∀ k : ℕ, T < k → penalty ε k ≤ ((k:ℝ)^k)⁻¹

theorem choose_cover (h : 0 < ε) (K : ℕ) : ∃ T ≥ K, Covered ε T := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4/ε^2)
  refine ⟨max K N,le_max_left ..,h.le,?_⟩
  intro k hk
  have h₁ : 4/ε^2 < (k:ℝ) := hN.trans (by exact_mod_cast (show N < k by omega))
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hg : Real.log k ≤ ε*k := by
    have ht : 2*Real.sqrt k ≤ ε*k := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hk'.le]
      have := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp h₁
      nlinarith [mul_lt_mul_of_pos_right this hk']
    have hp := Real.sqrt_pos.mpr hk'
    have hh := Real.log_le_sub_one_of_pos hp
    have he := Real.log_pow (Real.sqrt k) 2
    rw [Real.sq_sqrt hk'.le] at he
    push_cast at he
    linarith
  rw [← Real.exp_log (pow_pos hk' k),← Real.exp_neg,penalty,
    Real.exp_le_exp,Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hg hk'.le]

theorem fraction_pos (T d k : ℕ) : 0 < fraction T d k := by
  rcases k.eq_zero_or_pos with h|h
  · subst k
    rw [fraction_small d (Nat.zero_le T)]
    exact zero_lt_one
  exact lt_of_lt_of_le (by positivity) (fraction_bound T d h)

theorem Covered.le (h : Covered ε T) (d k : ℕ) : penalty ε k ≤ fraction T d k := by
  rcases le_or_gt k T with he|he
  · rw [fraction_small d he]
    exact penalty_le h.1 _
  exact (h.2 k he).trans (fraction_bound T d (by omega))

def thin (ε : ℝ) (T : ℕ) (s : Slot d) :=
  penalty ε s.1 / fraction T d s.1 * bit (Admitted T s)

theorem thin_nn (ε : ℝ) (T : ℕ) (s : Slot d) : 0 ≤ thin ε T s :=
  mul_nonneg (div_nonneg (Real.exp_pos _).le (fraction_pos _ _ _).le) (bit_nn _)

theorem thin_le (h : Covered ε T) (s : Slot d) : thin ε T s ≤ 1 :=
  (mul_le_of_le_one_left (bit_nn _) ((div_le_one (fraction_pos ..)).mpr (h.le d s.1))).trans
    (bit_le _)

theorem thin_small {s : Slot d} (h : s.1 ≤ T) : thin ε T s = penalty ε s.1 := by
  rw [thin,bit_true (show Admitted T s from .inl h),fraction_small d h,div_one,mul_one]

theorem thin_active {s : Slot d} (h : thin ε T s ≠ 0) : Admitted T s := by
  by_contra he
  exact h (by rw [thin,bit_false he,mul_zero])

theorem thin_average (ε : ℝ) (T d k : ℕ) :
    uniform (Times d k) (fun v => thin (d := d) ε T ⟨k,v⟩) = penalty ε k := by
  simp only [thin,Mean.scale]
  exact div_mul_cancel₀ _ (fraction_pos T d k).ne'

theorem push_clock {w : Slot d → ℝ} {p : ℕ → ℝ}
    (h : ∀ k, (∑ v : Times d k, w ⟨k,v⟩) = p k) :
    Push w Sigma.fst p := by
  intro k
  let e := fun v : Times d k => (⟨k,v⟩ : Slot d)
  have hi : Function.Injective e := by intro a b he; simpa [e] using he
  apply (hi.hasSum_iff ?_).mp
  · rw [← h k]
    exact (hasSum_fintype _).congr_fun fun v => by simp [e,bit]
  rintro ⟨l,v⟩ hv
  have hg : l ≠ k := by rintro rfl; exact hv ⟨v,rfl⟩
  simp [bit,hg]

theorem clock_thin (t ε : ℝ) (T d : ℕ) :
    Push (fun s : Slot d => clock t s * thin ε T s) Sigma.fst (damp t ε) := by
  apply push_clock
  intro k
  change (∑ v : Times d k, (poisson t k / (Fintype.card (Times d k):ℝ)) *
    thin (d := d) ε T ⟨k,v⟩) = _
  rw [← mul_sum,div_mul_eq_mul_div,mul_div_assoc,damp]
  exact congrArg (poisson t k * ·) (thin_average ε T d k)

end QXY.Ray
