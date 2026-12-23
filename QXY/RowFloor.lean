module

public import QXY.Row
public import QXY.ClosedRoute
public import QXY.Particle
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform exponential floor for the quarter-twist deficit. All L! orders contribute. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace

namespace QXY

variable {m n l : ℕ} {c J β : ℝ}

theorem level_perm {f : List (Arc n) → ℝ} {a : ℝ}
    (p : Equiv.Perm (Fin l) → Fin l → Arc n) (hp : Function.Injective p)
    (hf : ∀ u, 0 ≤ f u)
    (h : ∀ σ, (l.factorial : ℝ)⁻¹ * a ≤ f (List.ofFn (p σ))) :
    a ≤ level l f := by
  have hc : 0 < (l.factorial : ℝ) := by positivity
  calc
    a = ∑ _ : Equiv.Perm (Fin l), (l.factorial : ℝ)⁻¹ * a := by
      rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ ≤ ∑ σ, f (List.ofFn (p σ)) := sum_le_sum fun σ _ => h σ
    _ = ∑ q ∈ univ.image p, f (List.ofFn q) := by rw [sum_image hp.injOn]
    _ ≤ level l f := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hf _)

theorem row_deficit (hc : 0 ≤ c) (m n : ℕ) (i : Bool) :
    (c / ((m:ℝ)+2))^(side n) * (Fintype.card (State m n) : ℝ) ≤
      deficit m (inside (axisRow n i) c) i := by
  let w := inside (axisRow n i) c
  have hs := deficit_sum m w i
  have hn := deficitWord_nn m (inside_nn (axisRow n i) hc) i
  refine le_trans ?_ ((hs.summable.le_tsum (side n) (fun l _ => level_nn hn l)).trans_eq hs.tsum_eq)
  apply level_perm (rowSeq i) (row_inj i) hn
  intro σ
  have s := row_ends i (visit σ) src σ (row_src i σ)
  have d := row_ends i ((visit σ).trans (Equiv.addRight 1)) dst σ (row_dst i σ)
  have he := closed_route s.1 d.1 s.2 d.2 m
  rw [row_card] at he
  change _ ≤ deficitWord m (inside (axisRow n i) c) i (rowWord i σ)
  rw [deficitWord, oscillation, row_wind, Int.cast_one, mul_one, Real.cos_pi_div_two,
    sub_zero, mul_one, wt, mul_one, row_factor,
    show (rowWord i σ).length = side n from List.length_ofFn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

def floorRate (m : ℕ) (J β : ℝ) :=
  8 * (β*J) * cap m ^ 2 - Real.log (β*J/((m:ℝ)+2))

theorem D_floor (hJ : 0 < J) (hβ : 0 < β) (m n : ℕ) (i : Bool) :
    Real.exp (-floorRate m J β * (side n : ℝ)) ≤ D m n J β i := by
  let P := axisRow n i
  have hc := (mul_pos hβ hJ).le
  have hd := deletion_cost hJ.le hβ.le m P
  have he := (gen_nn (inside_nn Pᶜ hc) m).trace_exp_pos
  have h := (mul_le_mul_of_nonneg_right (row_deficit hc m n i) he.le).trans
    (cut_deficit P hc m i)
  rw [deficit_const hJ.le hβ.le, mul_right_comm] at h
  have hdim : 0 < (Fintype.card (State m n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hs := (le_of_mul_le_mul_right h hdim).trans
    (mul_le_mul_of_nonneg_left hd (D_pos hJ hβ m n i).le)
  rw [← mul_assoc] at hs
  have ht := le_of_mul_le_mul_right hs he
  rw [show P.card = side n from row_card n i] at ht
  have hx : 0 < β * J / ((m:ℝ)+2) := by positivity
  rw [floorRate, show -(8 * (β*J) * cap m ^ 2 - Real.log (β*J/((m:ℝ)+2))) *
      (side n:ℝ) = (side n:ℝ) * Real.log (β*J/((m:ℝ)+2)) -
      8 * (side n:ℝ) * (β*J) * cap m ^ 2 by ring, Real.exp_sub,
    Real.exp_nat_mul, Real.exp_log hx, div_le_iff₀ (Real.exp_pos _)]
  exact ht

end QXY
