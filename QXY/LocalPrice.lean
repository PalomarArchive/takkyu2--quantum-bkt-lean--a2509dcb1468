module

public import QXY.TwoEnds
public import QXY.ThermalTag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum site prices while measuring just the subset assigned to magnetization. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Matrix NormedSpace QXY.Ray QXY.Rough
open scoped Matrix.Norms.Operator

variable {m n : ℕ} {σ τ : State m n} {S : Finset (Site n)}
  {a c ρ : ℝ} {g : Arc n → ℝ}

def spent (a c : ℝ) (x : Site n) (g : Arc n → ℝ) (b : Bool)
    (σ τ : State m n) (w : List (Arc n)) :=
  readingCost g w + (if b then measuredPair a c σ τ x else 0) - a*cap m^2*doubled g

def monitored (b : S → Bool) := (univ.filter (fun x : S => b x = true)).image Subtype.val

theorem sum_read (U : S → Arc n → ℝ) (w : List (Arc n)) :
    readingCost (aggregate U) w = ∑ x, readingCost (U x) w := by
  simp only [readingCost,aggregate,sum_mul]
  rw [sum_comm]

theorem sum_mon (b : S → Bool) (f : Site n → ℝ) :
    ∑ x ∈ monitored b, f x = ∑ x : S, (if b x then f x else 0) := by
  rw [monitored,sum_image Subtype.val_injective.injOn,sum_filter]

theorem sum_spent (ha : 0 ≤ a) {U : S → Arc n → ℝ} (h : ∀ x, AtSite x.val (U x))
    {b : S → Bool} {w : List (Arc n)}
    (h' : ∀ x, ρ ≤ spent a c x.val (U x) (b x) σ τ w) :
    S.card*ρ ≤ tickBill a c (aggregate U) (monitored b) σ τ w := by
  have ht := sum_le_sum (s:=univ) fun x _ => h' x
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,spent,sum_sub_distrib,
    sum_add_distrib,← mul_sum] at ht
  rw [tickBill,sum_mon,sum_read]
  exact ht.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (total_ends h)
    (mul_nonneg ha (sq_nonneg _))) _)

structure Catalogue (a c ρ : ℝ) (F : Site n → State m n → State m n → List (Arc n) → Prop)
    (T : Site n → Type) where
  g : ∀ x, T x → Arc n → ℝ
  b : ∀ x, T x → Bool
  loc : ∀ x t, AtSite x (g x t)
  nn : ∀ x t v, 0 ≤ g x t v
  earns : ∀ x σ τ u, F x σ τ u → ∃ t, ρ ≤ spent a c x (g x t) (b x t) σ τ u

variable {F : Site n → State m n → State m n → List (Arc n) → Prop}
  {T : Site n → Type} [∀ x, Fintype (T x)]

abbrev Chooses (S : Finset (Site n)) (T : Site n → Type) := ∀ x : S, T x.val

theorem Catalogue.joint (C : Catalogue a c ρ F T) (hn : Even (side n)) (ha : 0 < a)
    (hc : 0 ≤ c) (ht : 1 ≤ a+c) (S : Finset (Site n)) :
    Real.exp (S.card*ρ) * observe a (exterior m n hc)
        (fun i u => ∀ x ∈ S, F x i.1.1 i.1.2 u) ≤
      Fintype.card (Chooses S T) * part m n (a+c) := by
  let W := fun t : Chooses S T => aggregate (S := S) (fun x => C.g x.val (t x))
  let Q := fun t : Chooses S T => monitored (S := S) (fun x => C.b x.val (t x))
  refine charge_tag (W := W) (Q := Q) (F := fun σ τ u => ∀ x ∈ S, F x σ τ u) hn ha hc ht
    (fun t v => sum_nonneg (fun x _ => C.nn _ _ _)) ?_
  intro σ τ u h
  have he (x : S) := C.earns x.val σ τ u (h x.val x.property)
  choose t ht using he
  exact ⟨t,sum_spent ha.le (fun x => C.loc _ _) ht⟩

end QXY.Mark
