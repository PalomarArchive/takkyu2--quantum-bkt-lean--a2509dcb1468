module

public import QXY.TileStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reflection invariance of the unoriented square energy. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

variable {f g : Plane → ℝ} {A : Plane → Plane}

def reflectX (x : Plane) : Plane := (-x.1,x.2)
def reflectY (x : Plane) : Plane := (x.1,-x.2)

structure Mirror (A : Plane → Plane) : Prop where
  back : Function.Involutive A
  level : ∀ x, lev (A x) = lev x
  edge : ∀ x y, neighbor x y → neighbor (A x) (A y)

theorem mirror_x : Mirror reflectX where
  back := by intro x; simp [reflectX]
  level := by intro x; simp [lev_eq,reflectX]
  edge := by intro x y; simp only [neighbor,stepTo,reflectX]; omega

theorem mirror_y : Mirror reflectY where
  back := by intro x; simp [reflectY]
  level := by intro x; simp [lev_eq,reflectY]
  edge := by intro x y; simp only [neighbor,stepTo,reflectY]; omega

theorem Mirror.preserves (ha : Mirror A) (m : ℕ) (f : Plane → ℝ) :
    series (edges m) (f ∘ A) = series (edges m) f := by
  have he (g : Plane → ℝ) : series (seen m) g = 2 * series (edges m) g := by
    rw [series,all_seen,sum_union (swapped_disjoint m),sum_image Prod.swap_injective.injOn,two_mul]
    congr 1
    refine sum_congr rfl fun _ _ => sub_sq_comm ..
  have hh (e : Edge) (he : e ∈ seen m) : (A e.1,A e.2) ∈ seen m := by
    simp only [in_seen,in_star,in_tile,ha.level] at he ⊢
    exact ⟨he.1,he.2.1,ha.edge _ _ he.2.2⟩
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← he,← he,series,series]
  refine sum_bij (fun e _ => (A e.1,A e.2)) hh ?_ ?_ (fun _ _ => rfl)
  · intro e _ d _ h
    exact Prod.ext (ha.back.injective (congrArg Prod.fst h))
      (ha.back.injective (congrArg Prod.snd h))
  intro e he
  exact ⟨_,hh e he,Prod.ext (ha.back e.1) (ha.back e.2)⟩

theorem series_par (m : ℕ) (f g : Plane → ℝ) :
    series (edges m) (f+g) + series (edges m) (f-g) =
      2 * (series (edges m) f + series (edges m) g) := by
  simp only [series,Pi.add_apply,Pi.sub_apply,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun e _ => by ring

end QXY.Rings
