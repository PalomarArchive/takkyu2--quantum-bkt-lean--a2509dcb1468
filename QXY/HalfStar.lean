module

public import QXY.LevelBill
public import QXY.StarGrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the four outgoing and four incoming bonds. Their centered prefix errors have opposite signs. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Polar
variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}

def half (x : Site n) (b : Bool) :=
  univ.filter fun a : Arc n => x = (if b then src a else dst a)

theorem half_hit (h : a ∈ half x b) : hit x a := by
  have he := (mem_filter.mp h).2
  cases b
  · exact .inr he
  exact .inl he

theorem half_card (x : Site n) (b : Bool) : (half x b).card = 4 := by
  have he : half x true = spokes {x} := by ext a; simp [half,spokes,eq_comm]
  have hs : (half x true).card = 4 := by rw [he,spokes_card]; simp
  cases b
  · have ht : half x false = (half x true).image rev := by
      ext a
      simp only [half,mem_filter,mem_univ,true_and,mem_image,Bool.false_eq_true,ite_false,ite_true]
      exact ⟨fun ha => ⟨rev a,by simpa,rev_rev a⟩,by rintro ⟨a,ha,rfl⟩; simpa⟩
    rw [ht,card_image_of_injective _ (Function.Involutive.injective rev_rev),hs]
  exact hs

theorem jump_split (x : Site n) (f : Arc n → ℝ) :
    ∑ a, jump x a * f a = ∑ a ∈ half x true, f a - ∑ a ∈ half x false, f a := by
  simp [jump,sub_mul,sum_sub_distrib,half,sum_filter,bit,ite_mul]

def directed (x : Site n) (b : Bool) (u : List (Arc n)) :=
  ∑ a ∈ half x b, Ray.frequency a u

def reach (σ τ : State m n) (x : Site n) :=
  max |mz (σ x)| |mz (τ x)|

def slack (σ τ : State m n) (x : Site n) :=
  78/100*cap m - 345/2 - reach σ τ x

def ValidWord (σ τ : State m n) (x : Site n) (u : List (Arc n)) :=
  InsideMeter σ τ x ∧ ¬Crowded 42 u x ∧ ∀ b, (directed x b u:ℝ) ≤ slack σ τ x

def gap (σ τ : State m n) (x : Site n) (k : ℕ) := budget/2+2*lossAt σ τ x k

def lapse (m n : ℕ) : Loss m n where
  value σ τ u x := if ValidWord σ τ x u then min 1 (gap σ τ x (localCount x u)) else 1
  nn _ _ _ _ := by
    split
    · exact le_min zero_le_one (add_nonneg (by norm_num [budget]) (mul_nonneg (by norm_num) (lossAt_nn ..)))
    exact zero_le_one
  le _ _ _ _ := by split <;> first | exact min_le_left .. | exact le_rfl

end QXY.Mark
