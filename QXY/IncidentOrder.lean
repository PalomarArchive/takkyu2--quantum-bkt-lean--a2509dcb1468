module

public import QXY.AverageRemoval
public import QXY.FieldPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The erasure estimate applies to any subset of the actual incident clocks at distinct times. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Mark
variable {m n d : ℕ} {I : Type} [Fintype I] {s : Schedule d I}

theorem incident_chronology (p : I → Arc n) (hs : Separate s)
    (σ τ : State m n) (x : Site n) :
    Chronology (Mark.phase σ τ x) (inc x (cloud p s)) Prod.fst (fun u => jump x u.2) := by
  have hp := cap_pos m
  refine ⟨show 0 < 1/(2*cap m) by positivity,⟨?_⟩,?_,?_⟩
  · intro i hi
    have hh := hit_jump (mem_filter.mp hi).2
    by_cases he : x = src i.2
    · rw [bit_true he] at hh
      exact Or.inl (by linarith)
    rw [bit_false he] at hh
    exact Or.inr (by linarith)
  · intro i hi j hj he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_filter.mp (show i ∈ inc x (cloud p s) from hi)).1
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_filter.mp (show j ∈ inc x (cloud p s) from hj)).1
    exact congrArg (markTime p) (hs hv hw he)
  intro i hi j hj ht
  simp only [Mark.phase,advance,bit_true ht,bit_false ht.not_gt,bit_false ht.ne,bit_false ht.ne']
  constructor <;> field_simp <;> ring

end QXY.Polar
