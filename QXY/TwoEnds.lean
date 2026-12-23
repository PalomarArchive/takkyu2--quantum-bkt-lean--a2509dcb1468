module

public import QXY.JointMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge overlapping tilts to the two endpoints of each directed bond. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open Matrix NormedSpace QXY.Ray QXY.Rough
open scoped Matrix.Norms.Operator

variable {m n : ℕ} {σ τ : State m n} {S : Finset (Site n)}
  {a c ρ : ℝ} {g : Arc n → ℝ}

def doubled (g : Arc n → ℝ) := ∑ v, ((Real.exp (2*g v)-1)/2)

def AtSite (x : Site n) (g : Arc n → ℝ) := ∀ v, ¬hit x v → g v = 0

def aggregate (U : S → Arc n → ℝ) (v : Arc n) := ∑ x, U x v

theorem two_sites {D : Type} (s : Finset D) (f : D → ℝ) (h : s.card ≤ 2) :
    Real.exp (∑ x ∈ s, f x) - 1 ≤ ∑ x ∈ s, (Real.exp (2*f x)-1)/2 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  let T := s.erase x
  have hh : T.card ≤ 1 := by
    unfold T
    rw [card_erase_of_mem hx]; omega
  have hv : ∑ x ∈ T, (Real.exp (2*f x)-1)/2 =
      (Real.exp (2*∑ x ∈ T, f x)-1)/2 := by
    rcases T.eq_empty_or_nonempty with ht|⟨y,hy⟩
    · simp [ht]
    have ha := card_eq_one.mp (show T.card = 1 by have := card_pos.mpr ⟨y,hy⟩; omega)
    obtain ⟨w,hw⟩ := ha
    simp [hw]
  rw [← insert_erase hx,sum_insert (notMem_erase _ _),sum_insert (notMem_erase _ _),
    hv,Real.exp_add,two_mul,two_mul,Real.exp_add,Real.exp_add]
  nlinarith [sq_nonneg (Real.exp (f x)-Real.exp (∑ y ∈ T, f y))]

theorem two_ends {U : S → Arc n → ℝ} (h : ∀ x, AtSite x.val (U x)) (v : Arc n) :
    Real.exp (aggregate U v)-1 ≤ ∑ x, (Real.exp (2*U x v)-1)/2 := by
  let T := univ.filter (fun x : S => hit x.val v)
  have ht : T.card ≤ 2 := by
    have hu := hit_weight S v
    rw [← sum_coe_sort S (fun x => bit (hit x v))] at hu
    have hh : (∑ x : S, bit (hit x.val v)) = (T.card:ℝ) := by
      unfold T
      rw [← sum_boole]
      exact sum_congr rfl fun x _ => by by_cases he : hit x.val v <;> simp [bit,he]
    rw [hh] at hu
    exact_mod_cast hu
  have hz (x : S) (_ : x ∈ univ) (hx : x ∉ T) : U x v = 0 :=
    h x v (fun he => hx (mem_filter.mpr ⟨mem_univ _,he⟩))
  rw [aggregate,← sum_subset (subset_univ T) hz,← sum_subset (subset_univ T)
    (f := fun x => (Real.exp (2*U x v)-1)/2) (fun x hx hu => by simp [hz x hx hu])]
  exact two_sites T _ ht

theorem total_ends {U : S → Arc n → ℝ} (h : ∀ x, AtSite x.val (U x)) :
    overhead (aggregate U) ≤ ∑ x, doubled (U x) := by
  refine le_trans (sum_le_sum fun v _ => two_ends h v) ?_
  rw [sum_comm]; exact le_rfl

end QXY.Mark
