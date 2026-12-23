module

public import QXY.BosonLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Splitting the zero-probe law and paying only at the endpoints for the two other laws. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {n m ν d : ℕ} {p : Settings} {s : Script n d} {x : Site n}
  {σ τ : State m n} {q : Shot n} {B : Finset (Site n)}

def tagAt (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n) (B : Finset (Site n))
    (s : Script n d) (x : Site n) :=
  if x ∈ B then residual p ν σ τ q x s else solid p ν σ τ x s

def tags (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n) (B : Finset (Site n))
    (s : Script n d) := ∏ x, tagAt p ν σ τ q B s x

def dye (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n) (B : Finset (Site n))
    (s : Script n d) := law p.t s * tags p ν σ τ q B s * bit (balanced σ τ q s)

def siteMass (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n) (s : Script n d) :=
  seen ν p.t (standard n) (pureRate n) q σ τ s

theorem mass_eq (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n) (s : Script n d) :
    siteMass p ν σ τ q s =
      law p.t s * (∏ x, visits m ν p.t x s (σ x).val 1 q) * bit (balanced σ τ q s) := by
  rw [siteMass,seen,show pureRate n = fun _ : Arc n => (1:ℝ) from rfl,factor_const,one_pow,one_mul]
  rfl

theorem tags_nn (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n) (B : Finset (Site n))
    (s : Script n d) : 0 ≤ tags p ν σ τ q B s :=
  prod_nonneg fun _ _ => by rw [tagAt]; split; exact residual_nn ..; exact solid_nn ..

theorem dye_nn (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n) (B : Finset (Site n))
    (s : Script n d) : 0 ≤ dye p ν σ τ q B s :=
  mul_nonneg (mul_nonneg ((law_weight p.positive.le _).nn _) (tags_nn ..)) (bit_nn _)

theorem tags_eq (h : ∀ x ∈ B, ¬ touches x q) (p : Settings) (ν : ℕ) (σ τ : State m n)
    (s : Script n d) : tags p ν σ τ q B s = tags p ν σ τ none B s := by
  refine prod_congr rfl fun x hx => ?_
  by_cases he : x ∈ B
  · rw [tagAt,tagAt,ite_eq_left he,ite_eq_left he,residual,ite_eq_right (h x he),residual,
      ite_eq_right (by simp [touches])]
  simp [tagAt,he]

theorem dye_sum (h : Stable p ν) (hm : 2*ν ≤ m) (σ τ : State m n) (s : Script n d) :
    ∑ B, dye p ν σ τ none B s = siteMass p ν σ τ none s := by
  unfold dye tags tagAt
  rw [← sum_mul,← mul_sum,sum_select (fun x => residual p ν σ τ none x s)
    (fun x => solid p ν σ τ x s),mass_eq]
  by_cases hb : balanced σ τ none s
  · simp only [fun x => site_split h hm hb (x:=x) (by simp [touches])]
  rw [bit_false hb,mul_zero,mul_zero]

theorem dye_total (h : Stable p ν) (hm : 2*ν ≤ m) (σ τ : State m n) (q : Shot n)
    (s : Script n d) : ∑ B, dye p ν σ τ q B s ≤ 4 * siteMass p ν σ τ q s := by
  unfold dye tags tagAt
  rw [← sum_mul,← mul_sum,sum_select (fun x => residual p ν σ τ q x s)
    (fun x => solid p ν σ τ x s),mass_eq]
  by_cases hb : balanced σ τ q s
  · have hh : (1:ℝ)/4 ≤ coupon q := by cases q <;> norm_num [coupon]
    rw [coupon_eq] at hh
    rw [bit_true hb,mul_one,mul_one,mul_left_comm (4:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ ((law_weight p.positive.le _).nn _)
    have he := prod_le_prod₀ (s:=univ) (fun x _ => mul_nonneg (discount_nn ..)
      (add_nonneg (residual_nn ..) (solid_nn ..))) (fun x _ => site_under h hm hb x)
    rw [prod_mul_distrib] at he
    have ht := (mul_le_mul_of_nonneg_right hh
      (prod_nonneg fun _ _ => add_nonneg (residual_nn ..) (solid_nn ..))).trans he
    linarith
  simp [bit_false hb]

theorem dye_le (h : Stable p ν) (hm : 2*ν ≤ m) (σ τ : State m n) (q : Shot n)
    (B : Finset (Site n)) (s : Script n d) :
    dye p ν σ τ q B s ≤ 4 * siteMass p ν σ τ q s :=
  (single_le_sum (f:=fun A => dye p ν σ τ q A s)
    (fun _ _ => dye_nn ..) (mem_univ B)).trans (dye_total h hm σ τ q s)

theorem dye_weight (h : Stable p ν) (hm : 2*ν ≤ m) (σ τ : State m n) (q : Shot n)
    (B : Finset (Site n)) (d : ℕ) : Weight (dye (d:=d) p ν σ τ q B) :=
  ⟨dye_nn p ν σ τ q B,Summable.of_nonneg_of_le (dye_nn p ν σ τ q B) (dye_le h hm σ τ q B)
    ((seen_weight p.positive.le (default_env n) ν q σ τ d).sum.mul_left 4)⟩

def damage (p : Settings) (ν : ℕ) (σ : State m n) (s : Script n d) (x : Site n) :=
  if typical p ν σ s x then tiny else 1

theorem dye_bad (h : Stable p ν) (hm : 2*ν ≤ m) (σ τ : State m n)
    (s : Script n d) (S : Finset (Site n)) :
    (∑ B, dye p ν σ τ none B s * bit (S ⊆ B)) ≤
      siteMass p ν σ τ none s * ∏ x ∈ S, damage p ν σ s x := by
  rw [mass_eq]
  by_cases hb : balanced σ τ none s
  · simp only [dye,bit_true hb,mul_one,tags,tagAt,mul_assoc,← mul_sum]
    rw [select_subset (fun x => residual p ν σ τ none x s) (fun x => solid p ν σ τ x s)]
    apply mul_le_mul_of_nonneg_left _ ((law_weight p.positive.le d).nn s)
    have he : (∏ x ∈ S, damage p ν σ s x) = ∏ x, if x ∈ S then damage p ν σ s x else 1 := by
      rw [prod_ite_mem,univ_inter]
    rw [he,← prod_mul_distrib]
    refine prod_le_prod₀ ?_ ?_
    · intro x _
      split
      · exact residual_nn ..
      exact add_nonneg (residual_nn ..) (solid_nn ..)
    intro x _
    have hk := site_split h hm hb (x:=x) (by simp [touches])
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx,ite_eq_left hx,damage]
      split
      · next h' => rw [mul_comm]; exact residual_fraction h hm hb h'
      rw [mul_one,← hk]
      exact le_add_of_nonneg_right (solid_nn ..)
    rw [ite_eq_right hx,ite_eq_right hx,hk,mul_one]
  simp [dye,bit_false hb]

end QXY.Bose
