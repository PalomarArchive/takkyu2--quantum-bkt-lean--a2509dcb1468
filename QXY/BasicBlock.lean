module

public import QXY.Constraint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only four dual corners need to be fixed at a deleted vertex. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n : ℕ}

def BoundaryOne (B : Finset (Site n)) (a : Stream n → ℝ) :=
  ∀ f, Direction n f → (∀ x, Whole f x) → (∀ c ∈ B, StillAt f c 1) → Period a (curl n f)

theorem basic_block {B : Finset (Site n)} {f : Plane → ℝ}
    (hf : ∀ c ∈ B, StillAt f c 1) : Blocked B (curl n f) := by
  intro e he
  obtain ⟨c,hc,v,hv,hl,hr⟩ : ∃ c ∈ B, ∃ v, project n v = c ∧
      sep v (left e) ≤ 1 ∧ sep v (right e) ≤ 1 := by
    by_cases hu : e.1 ∈ B
    · exact ⟨e.1,hu,_,project_pick _,(dual_ends e).2⟩
    refine ⟨tip e,of_not_not (fun hv => he ⟨hu,hv⟩),pick e.1 + if e.2 then unitV else unitH,?_,?_⟩
    · rw [map_add,project_pick]
      rcases e with ⟨x,i⟩
      cases i <;> simp [tip,step,unitV,unitH,project]
    rcases e with ⟨x,i⟩
    cases i <;> simp [sep,left,right,unitH,unitV]
  rw [curl_at,hf c hc v hv _ hl,hf c hc v hv _ hr,sub_self]

theorem basic_boundary (B : Finset (Site n)) (D : Site n → ℝ) :
    BoundaryOne B (condition B D) := by
  rintro f ⟨p,hf⟩ hi hb x
  have he : IntegerFlow (curl n f) := by
    intro e
    obtain ⟨u,hu⟩ := hi (left e)
    obtain ⟨v,hv⟩ := hi (right e)
    exact ⟨u-v,by rw [curl_at,hu,hv,Int.cast_sub]⟩
  have hd : Charges D (x+curl n f) ↔ Charges D x := by
    simp only [Charges,map_add,source_curl hf,add_zero]
  have hg : Blocked B (x+curl n f) ↔ Blocked B x := by
    have h := basic_block hb
    refine forall_congr' fun e => forall_congr' fun h' => ?_
    rw [Pi.add_apply,h e h',add_zero]
  rw [condition,condition,integers_add he,hd,hg]

end QXY.Rough
