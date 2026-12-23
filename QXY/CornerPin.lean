module

public import QXY.Corners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both dual endpoints of every deleted bond lie inside a selected block. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough
variable {n : ℕ} {B T : Finset (Site n)}

def elbow (i : Option Bool) : Plane := i.elim 0 (fun b => if b then unitV else unitH)

theorem elbow_at (x : Site n) (i : Option Bool) :
    x + project n (elbow i) = corner x i := by
  rcases i with _|(_|_) <;> simp [corner,elbow,unitH,unitV,step,project]

theorem Covers.block (h : Covers B T) {f : Plane → ℝ}
    (hf : ∀ c ∈ T, StillAt f c 1) : Blocked B (curl n f) := by
  intro e he
  obtain ⟨c,hc,v,hv,hl,hr⟩ : ∃ c ∈ T, ∃ v, project n v = c ∧
      sep v (left e) ≤ 1 ∧ sep v (right e) ≤ 1 := by
    by_cases hu : e.1 ∈ B
    · obtain ⟨c,hc,i,hi⟩ := h.cover _ hu
      refine ⟨c,hc,pick e.1-elbow i,?_,?_⟩
      · rw [map_sub,project_pick,sub_eq_iff_eq_add,elbow_at,hi]
      rcases e with ⟨x,j⟩
      cases j <;> rcases i with _|(_|_) <;> simp [sep,left,right,unitH,unitV,elbow]
    obtain ⟨c,hc,i,hi⟩ := h.cover (tip e) (of_not_not (fun hv => he ⟨hu,hv⟩))
    refine ⟨c,hc,pick e.1 + elbow (some e.2) - elbow i,?_,?_⟩
    · rw [map_sub,map_add,project_pick,sub_eq_iff_eq_add,elbow_at,elbow_at,hi]
      rfl
    rcases e with ⟨x,j⟩
    cases j <;> rcases i with _|(_|_) <;> simp [sep,left,right,unitH,unitV,elbow]
  rw [curl_at,hf c hc v hv _ hl,hf c hc v hv _ hr,sub_self]

theorem Covers.boundary (h : Covers B T) (D : Site n → ℝ) :
    BoundaryOne T (condition B D) := by
  rintro f ⟨p,hf⟩ hi hb x
  have he : IntegerFlow (curl n f) := by
    intro e
    obtain ⟨u,hu⟩ := hi (left e)
    obtain ⟨v,hv⟩ := hi (right e)
    exact ⟨u-v,by rw [curl_at,hu,hv,Int.cast_sub]⟩
  have hd : Charges D (x+curl n f) ↔ Charges D x := by
    simp only [Charges,map_add,source_curl hf,add_zero]
  have hg : Blocked B (x+curl n f) ↔ Blocked B x := by
    have h := h.block hb
    refine forall_congr' fun e => forall_congr' fun h' => ?_
    rw [Pi.add_apply,h e h',add_zero]
  rw [condition,condition,integers_add he,hd,hg]

end QXY.Polar
