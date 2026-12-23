module

public import QXY.ExchangeCoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent subset averages at all sites, even for stars sharing an edge. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {m n d : ℕ} {x : Site n} {σ τ : State m n}

variable {I : Type} {i : I} {S : Finset I}

def tagged (w : I → Moment n) (S : Finset I) (χ : I → Tint) (x : Site n) :=
  (S.filter (fun j => markAt x (w j).2 (χ j))).image w

theorem tagged_update (w : I → Moment n) (hi : i ∉ S) (χ : I → Tint) (x : Site n)
    (k : Tint) :
    tagged w (insert i S) (Function.update χ i k) x =
      keepMark (w i) x (tagged w S χ x) k := by
  have he (j : I) (hj : j ∈ S) : Function.update χ i k j = χ j :=
    Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  have ht : S.filter (fun j => markAt x (w j).2 (Function.update χ i k j)) =
      S.filter (fun j => markAt x (w j).2 (χ j)) :=
    filter_congr fun j hj => by rw [he j hj]
  simp only [tagged,filter_insert,Function.update_self,ht,keepMark]
  split <;> simp

theorem insert_coin (w : I → Moment n) (hw : Function.Injective w)
    (hi : i ∉ S) (x : Site n) (f : Finset (Moment n) → ℝ) :
    fair (inc x (S.image w)) (coin (w i) x f) =
      fair (inc x ((insert i S).image w)) f := by
  have ht : w i ∉ inc x (S.image w) := by
    rw [inc,mem_filter,mem_image]
    rintro ⟨⟨j,hj,h⟩,_⟩
    exact hi ((hw h) ▸ hj)
  rw [image_insert]
  by_cases hh : hit x (w i).2
  · rw [show inc x (insert (w i) (S.image w)) = insert (w i) (inc x (S.image w)) by
      simp [inc,filter_insert,hh],fair,fair,card_insert_of_notMem ht,pow_succ,
      sum_powerset_insert ht]
    simp only [coin,hh,ite_true,← sum_div,sum_add_distrib]
    ring
  simp [show coin (w i) x f = f by funext A; simp [coin,hh],hh,inc,filter_insert]

theorem coin_product [Fintype I] (w : I → Moment n) (hw : Function.Injective w)
    (S : Finset I) (g : Site n → Finset (Moment n) → ℝ) :
    (∑ χ : I → Tint, ∏ x, g x (tagged w S χ x)) =
      Fintype.card (I → Tint) * (∏ x, fair (inc x (S.image w)) (g x)) := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp [tagged,inc,fair]
  | @insert i S hi ih =>
    rw [← refresh i (fun χ => ∏ x, g x (tagged w (insert i S) χ x))]
    simp only [tagged_update w hi,average_pair]
    have he := ih (fun x => coin (w i) x (g x))
    simp only [insert_coin w hw hi] at he
    exact he

end QXY.Mark
