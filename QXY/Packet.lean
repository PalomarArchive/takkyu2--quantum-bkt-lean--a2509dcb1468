module

public import QXY.Tally
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The count form of the exponential generating function, tested against an arbitrary observable. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {I : Type} [Fintype I] [DecidableEq I] {l : ℕ}

def hits (u : Fin l → I) (i : I) := (univ.filter (fun j => u j = i)).card

omit [Fintype I] in
theorem hits_cons (i : I) (u : Fin l → I) : hits (Fin.cons i u) = addOne i (hits u) := by
  ext a
  rw [hits,card_filter,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,addOne,hits,card_filter]
  by_cases he : a = i <;> simp [he,Ne.symm,add_comm]

theorem hits_volume (u : Fin l → I) : volumeOf (hits u) = l := by
  rw [volumeOf]
  simp only [hits,card_filter]
  rw [sum_comm]
  simp

theorem peel (t : ℝ) (f : (I → ℕ) → ℝ) (l : ℕ) :
    ((l:ℝ)+1) * (∑ k ∈ layer I (l+1), packet t k * f k) =
    ∑ a : I, t * ∑ k ∈ layer I l, packet t k * f (addOne a k) := by
  simp only [← count_mark]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_mul,← Nat.cast_sum,← volumeOf,mem_layer.mp hk,Nat.cast_add_one]

theorem multinomial (t : ℝ) (f : (I → ℕ) → ℝ) (l : ℕ) :
    ∑ k ∈ layer I l, packet t k * f k =
      poisson t l * ∑ u : Fin l → I, f (hits u) := by
  induction l generalizing f with
  | zero =>
    rw [layer_zero,sum_singleton,Fintype.sum_unique]
    have he : hits (default : Fin 0 → I) = 0 := by ext; simp [hits]
    simp [he,packet,poisson]
  | succ l ih =>
    suffices h : ((l:ℝ)+1)*(∑ k ∈ layer I (l+1), packet t k * f k) =
        ((l:ℝ)+1)*(poisson t (l+1) * ∑ u : Fin (l+1) → I, f (hits u)) from
      mul_left_cancel₀ (by positivity : (l:ℝ)+1 ≠ 0) h
    rw [peel,← mul_assoc,poisson_step,← Equiv.sum_comp (Fin.consEquiv (n := l) fun _ => I),
      Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [ih (fun k => f (addOne a k))]
    simp only [Fin.consEquiv_apply,hits_cons,mul_assoc]

omit [DecidableEq I] in
theorem packet_weight {t : ℝ} (ht : 0 ≤ t) : Weight (packet (I := I) t) := by
  have h : Weight (poisson t) :=
    ⟨fun k => by unfold poisson; positivity,Real.summable_pow_div_factorial t⟩
  exact weight_product (D := fun _ => ℕ) (w := fun _ => poisson t) (fun _ => h)

theorem group_volume {p : (I → ℕ) → ℝ} (h : Summable p) :
    HasSum (fun l => ∑ k ∈ layer I l, p k) (∑' k, p k) := by
  refine (h.hasSum.tsum_fiberwise volumeOf).congr_fun fun l => ?_
  rw [_root_.tsum_subtype]
  rw [tsum_eq_sum (s := layer I l) (fun k hk => ?_)]
  · exact sum_congr rfl fun k hk => (Set.indicator_of_mem (mem_layer.mp hk :
        k ∈ volumeOf ⁻¹' ({l} : Set ℕ)) p).symm
  exact Set.indicator_of_notMem (fun he => hk (mem_layer.mpr he)) _

end QXY.Ray
