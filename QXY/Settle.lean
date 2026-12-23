module

public import QXY.HalfBill
public import QXY.JointLimit
public import QXY.MiddleMeter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for the actual local loss and sum over the unconditioned exterior. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Polar
variable {m n : ℕ} {σ τ : State m n} {x : Site n} {c : ℝ} {u : List (Arc n)}

def share (σ τ : State m n) (c : ℝ) (u : List (Arc n)) (x : Site n) (t : Token x) :=
  demand x t * Real.exp (Polar.spent (span m) c x (intensity x t)
    ((prices n).useGauge x t) σ τ u)

theorem share_nn (σ τ : State m n) (c : ℝ) (u : List (Arc n)) (x : Site n) (t : Token x) :
    0 ≤ share σ τ c u x t :=
  mul_nonneg ((prices n).nn x t) (Real.exp_pos _).le

theorem covered (t : Token x) {r : ℝ} (hd : demand x t = Real.exp (-r))
    (hs : r ≤ Polar.spent (span m) c x (intensity x t) ((prices n).useGauge x t) σ τ u) :
    1 ≤ (prices n).ledger σ τ (span m) c u x := by
  refine le_trans ?_ (single_le_sum (f := share σ τ c u x)
    (fun i _ => share_nn ..) (mem_univ t))
  rw [share,hd,← Real.exp_add]
  exact Real.one_le_exp (by linarith)

theorem fraction (hm : Tall m) (hi : InsideMeter σ τ x) (hc : 999*span m ≤ c) :
    gap σ τ x (localCount x u) ≤ (prices n).ledger σ τ (span m) c u x := by
  change _ ≤ ∑ t : Token x, share σ τ c u x t
  rw [Fintype.sum_option,gap]
  refine add_le_add ?_ (le_trans (earn_debt hm hi hc)
    (single_le_sum (f:=fun t => share σ τ c u x (some t)) (fun _ _ => share_nn ..)
      (mem_univ none)))
  change budget/2 ≤ budget/2 * Real.exp (Polar.spent (span m) c x (fun _ => 0) false σ τ u)
  simp [Polar.spent,readingCost,overhead]

theorem fits (hm : Tall m) (hc : 999*span m ≤ c) (σ τ : State m n) (u : List (Arc n))
    (x : Site n) : (lapse m n).value σ τ u x ≤ (prices n).ledger σ τ (span m) c u x := by
  change (if ValidWord σ τ x u then min 1 (gap σ τ x _) else 1) ≤ _
  split
  next h => exact le_trans (min_le_right ..) (fraction hm h.1 hc)
  next h =>
    unfold ValidWord at h
    by_cases hi : InsideMeter σ τ x
    case neg =>
      refine covered (some (some none)) (r := 199/10) rfl ?_
      change 199/10 ≤ Polar.spent (span m) c x (fun _ => 0) true σ τ u
      simpa [Polar.spent,overhead,readingCost] using out_of_range hm (span_pos m) hc hi
    replace h := fun hh => h ⟨hi,hh⟩
    rcases not_and_or.mp h with h|h
    · have hu : Crowded 42 u x := not_not.mp h
      unfold Crowded at hu
      push Not at hu
      obtain ⟨v,hv,hh⟩ := hu
      let a : ↥(near x) := ⟨v,mem_near.mpr hv⟩
      exact covered (some (some (some (.inr a)))) (r := 23) rfl (earn_one a hh)
    push Not at h
    obtain ⟨b,hb⟩ := h
    exact covered (some (some (some (.inl b)))) (r := 104/5) rfl (earn_half hm hi hc b hb)

theorem span_short (hm : Tall m) : span m ≤ 1/1000 := by
  rw [span,div_le_iff₀ (pow_pos (cap_pos m) _)]
  unfold Tall at hm
  nlinarith

def Cooling (m : ℕ) (z : ℝ) := 1 ≤ z ∧ (700 ≤ cap m ∨ 8/5 ≤ z)

theorem licensed_loss (hm : Tall m) (hc : 0 ≤ c) (ht : Cooling m (span m+c)) :
    LicensedLoss (exterior m n hc) := by
  intro S hs hv
  rw [joint_test (span_pos _).le hc,amount_eq (span_pos m).le hc]
  have hn : Polar.Normal m n (span m+c) := by
    intro S h
    rcases ht.2 with hv|hv
    · exact cold_meter hv ht.1 h
    exact middle_meter hm hv h
  have hd : 999*span m ≤ c := by linarith [span_short hm,ht.1]
  exact lt_of_le_of_lt ((prices n).joint (lapse m n) (fits hm hd) (span_pos _) hc hn
    total_price hs) (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by norm_num [smallRate])
      (by norm_num) (card_pos.mpr hv).ne') (part_pos ..))

end QXY.Mark
