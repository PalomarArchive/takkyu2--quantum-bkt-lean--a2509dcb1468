module

public import QXY.PauseSum
public import QXY.PageLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Marginalizing the independent diagonal clocks before testing any event in the hopping script. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix QXY.Ray

variable {m n ν d : ℕ} {u : Site n → ℝ} {w : Arc n → ℝ} {t : ℝ}

def Environment (u : Site n → ℝ) (w : Arc n → ℝ) :=
  Slots u ∧ (∀ x, 0 ≤ u x) ∧ (∀ e, 0 ≤ w e)

theorem default_env (n : ℕ) : Environment (standard n) (pureRate n) :=
  ⟨standard_slots n,fun _ => zero_le_one,fun _ => zero_le_one⟩

theorem hop_nn (m ν : ℕ) (x : Site n) (a : Arc n) (v : ℝ) : 0 ≤ hopValue m ν x a v := by
  rw [hopValue]
  split
  · exact lam_nn ..
  exact zero_le_one

theorem trail_nn (m ν : ℕ) (x : Site n) (s : Script n d) (v : ℝ) (a : Arc n) (r : Slot d) :
    0 ≤ hopTrail m ν x s v a r := prod_nonneg fun _ _ => hop_nn ..

theorem flight_nn (m ν : ℕ) (x : Site n) (s : Script n d) (v : ℝ) :
    0 ≤ flight m ν x s v := prod_nonneg fun _ _ => trail_nn ..

theorem adjusted_nn (m ν : ℕ) (x : Site n) (s : Script n d) (v : ℝ) (q : Shot n) :
    0 ≤ adjusted m ν x s v q := mul_nonneg (flight_nn ..) (tip_nn ..)

def visits (m ν : ℕ) (t : ℝ) (x : Site n) (s : Script n d) (v a : ℝ) (q : Shot n) :=
  adjusted m ν x s v q * residence m ν t x s v a

theorem visits_nn (ht : 0 ≤ t) (m ν : ℕ) (x : Site n) (s : Script n d) (v a : ℝ)
    (q : Shot n) : 0 ≤ visits m ν t x s v a q :=
  mul_nonneg (adjusted_nn ..) (residence_nn ht ..)

def seen (ν : ℕ) (t : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) (q : Shot n) (σ τ : State m n)
    (s : Script n d) :=
  factor w (reading s) * (law t s * (∏ x, visits m ν t x s (σ x).val (u x) q) *
    bit (balanced σ τ q s))

theorem seen_nn (ht : 0 ≤ t) (hu : Environment u w) (ν : ℕ) (q : Shot n)
    (σ τ : State m n) (s : Script n d) : 0 ≤ seen ν t u w q σ τ s :=
  mul_nonneg (factor_nn hu.2.2 _) (mul_nonneg (mul_nonneg ((law_weight ht _).nn _)
    (prod_nonneg fun _ _ => visits_nn ht ..)) (bit_nn _))

def draw (ν : ℕ) (t : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) (q : Shot n) (σ τ : State m n)
    (v : List (Glyph n)) :=
  rebate m ν t ^ Fintype.card (Site n) * factor w (arcs v) * layer m ν u v q σ τ

theorem draw_nn (hu : Environment u w) (ν : ℕ) (t : ℝ) (q : Shot n) (σ τ : State m n)
    (v : List (Glyph n)) : 0 ≤ draw ν t u w q σ τ v :=
  mul_nonneg (mul_nonneg (pow_nonneg (rebate_pos ..).le _) (factor_nn hu.2.2 _))
    (((run_nn (high_self _ _) hu.1 _).mul (endOp_nn _ _ _)).smul (by positivity) _ _)

theorem factor_merge (w : Arc n → ℝ) (s : Script n d) (r : Rings n d) :
    factor w (arcs (reading (both s r))) = factor w (reading s) := by
  have he (v : List (Glyph n)) : factor w (arcs v) = (v.map (liftRate w)).prod := by
    induction v with
    | nil => rfl
    | cons a l ih =>
      cases a <;> simp [liftRate,factor] at * <;> simp [ih]
  rw [he]
  simp only [factor,reading,List.map_map,timeList_prod,Fintype.prod_sum_type,Function.comp_apply,
    toEvent,both,Sum.elim_inl,Sum.elim_inr,liftRate,prod_const_one,mul_one]
  rfl

theorem law_both (t : ℝ) (s : Script n d) (r : Rings n d) :
    law t (both s r) = law t s * law t r := by
  rw [law,Fintype.prod_sum_type]
  rfl

theorem marginal_draw (ht : 0 ≤ t) (hu : Environment u w) (ν : ℕ)
    (q : Shot n) (σ τ : State m n) (s : Script n d) :
    HasSum (fun r : Rings n d => law t (both s r) * draw ν t u w q σ τ (reading (both s r)))
      (seen ν t u w q σ τ s) := by
  let f (x : Site n) (r : Slot d) := clock t r * pause m ν x s (σ x).val (u x) r
  have h := series_product (w:=f) (D:=fun _ => Slot d)
    (fun x => (pause_summable ht (hu.2.1 x) m ν x s (σ x).val).hasSum)
    (fun _ _ => mul_nonneg (clock_nn ht _) (pause_nn ..))
  let b := factor w (reading s) * (law t s * (∏ x, adjusted m ν x s (σ x).val q) *
    bit (balanced σ τ q s)) * rebate m ν t ^ Fintype.card (Site n)
  have he : seen ν t u w q σ τ s = b * ∏ x, ∑' r, f x r := by
    simp only [seen,b,visits,residence,prod_mul_distrib,prod_const,card_univ,f]
    ring
  rw [he]
  refine (h.mul_left b).congr_fun fun r => ?_
  rw [law_both,draw,layer_entry hu.1,factor_merge]
  simp only [b,f,prod_mul_distrib,law]
  ring

end QXY.Bose
