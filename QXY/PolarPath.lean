module

public import QXY.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polar start bounds the ladder amplitude on every quiet arc. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m n d : ℕ} {p : Settings} {x : Site n} {s : Script n d}

theorem few_prefix (h : Few p.K x s) (u : Event (Arc n)) :
    |before x s u| ≤ 8*(p.T:ℝ) := by
  refine incident_abs x (fun a => earlier a (s a) u) (by positivity) ?_
  intro a ha
  rw [Nat.abs_cast]
  exact_mod_cast (earlier_le a (s a) u).trans ((h a ha).trans p.order)

theorem polar_arc (hl : Large p m) {j : Digit m} (hj : Far j) (h : Few p.K x s)
    {a : Arc n} (ha : hit x a) :
    atSlot m x s j.val a (s a) ≤ (4/5:ℝ) ^ counts s a := by
  have he : (4/5:ℝ) ^ counts s a = ∏ _ : Fin (s a).1, (4/5:ℝ) := by simp only [prod_const,card_univ,Fintype.card_fin,counts]
  rw [he]
  refine prod_le_prod₀ (fun _ _ => unit_nn ..) fun i _ => ?_
  rw [unitAt,ite_eq_left ha]
  apply far_amp hl hj
  have hh := abs_le.mp (few_prefix h ⟨stamp (s a) i,a,i.val⟩)
  rw [abs_le]
  constructor <;> linarith [bit_nn (x = src a),bit_le (x = src a)]

theorem atSlot_le (m : ℕ) (x : Site n) (s : Script n d) (v : ℝ) (a : Arc n) (r : Slot d) :
    atSlot m x s v a r ≤ 1 :=
  prod_le_one₀ (fun _ _ => unit_nn ..) fun _ _ => unit_le ..

def busy (p : Settings) (s : Script n d) := univ.filter fun x => ¬ Few p.K x s

def reduction (B : Finset (Site n)) (a : Arc n) := if a ∈ incident B then (1:ℝ) else 4/5

theorem polar_product (hl : Large p m) {σ : State m n} (hσ : AllFar σ)
    (s : Script n d) (a : Arc n) :
    (∏ x, atSlot m x s (σ x).val a (s a)) ≤ reduction (busy p s) a ^ counts s a := by
  by_cases h : a ∈ incident (busy p s)
  · rw [reduction,ite_eq_left h,one_pow]
    exact prod_le_one₀ (fun _ _ => atSlot_nn ..) fun _ _ => atSlot_le ..
  have hu : Few p.K (src a) s := by
    by_contra he
    exact h (mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mpr ⟨mem_univ _,he⟩)⟩)
  have he : reduction (busy p s) a ^ counts s a =
      ∏ x, if src a = x then (4/5:ℝ) ^ counts s a else 1 := by
    rw [Fintype.prod_ite_eq,reduction,ite_eq_right h]
  rw [he]
  refine prod_le_prod₀ (fun _ _ => atSlot_nn ..) fun x _ => ?_
  split
  · next hx => subst x; exact polar_arc hl (hσ _) hu (.inl rfl)
  exact atSlot_le ..

theorem fits_unique {σ τ τ' : State m n} (h : Fits σ τ s) (h' : Fits σ τ' s) : τ = τ' := by
  funext x
  exact Fin.ext (by exact_mod_cast (h x).symm.trans (h' x))

theorem physical_bound (σ : State m n) (s : Script n d) :
    ∑ τ, physical σ τ s ≤ ∏ x, path m x s (σ x).val := by
  refine unique_sum_le (prod_nonneg fun _ _ => path_nn ..) ?_
    (fun _ => mul_le_of_le_one_right (prod_nonneg fun _ _ => path_nn ..) (bit_le _))
  have h (τ) (hu : physical σ τ s ≠ 0) : Fits σ τ s := by
    by_contra he; exact hu (by rw [physical,bit_false he,mul_zero])
  exact fun τ τ' ht ht' => fits_unique (h τ ht) (h τ' ht')

theorem polar_bound (hl : Large p m) {σ : State m n} (hσ : AllFar σ) (s : Script n d) :
    (∑ τ, physical σ τ s) ≤ ∏ a, reduction (busy p s) a ^ counts s a := by
  refine (physical_bound σ s).trans ?_
  unfold path
  rw [prod_comm]
  exact prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => atSlot_nn ..) fun a _ =>
    polar_product hl hσ s a

end QXY.Ray
