module

public import QXY.Survival
public import QXY.Push
public import QXY.Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Prescribed divergence and blocked bonds for the discrete current. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

abbrev Current (n : ℕ) := Bond n → ℤ

variable {n : ℕ}

def realFlow (z : Current n) (e : Bond n) : ℝ := z e

theorem realFlow_inj : Function.Injective (realFlow (n := n)) := by
  intro z w he
  funext i
  exact_mod_cast (show (z i:ℝ) = (w i:ℝ) from congrFun he i)

def Clear (B : Finset (Site n)) (e : Bond n) := e.1 ∉ B ∧ tip e ∉ B

def Blocked (B : Finset (Site n)) (x : Stream n) := ∀ e, ¬Clear B e → x e = 0

def Charges (D : Site n → ℝ) (x : Stream n) := ∀ y, source y x = D y

def IntegerFlow (x : Stream n) := ∀ e, ∃ j : ℤ, x e = j

def condition (B : Finset (Site n)) (D : Site n → ℝ) (x : Stream n) :=
  bit (IntegerFlow x ∧ Charges D x ∧ Blocked B x)

theorem dist_tip (e : Bond n) : dist (tip e) e.1 ≤ 1 := by
  rcases e with ⟨x,i⟩
  rw [dist_symm]
  have he : project n (pick x + if i then unitV else unitH) = tip (x,i) := by
    rw [map_add,project_pick]
    cases i <;> simp [tip,step,unitV,unitH,project]
  refine (dist_le (project_pick x) he).trans ?_
  cases i <;> simp [sep,unitV,unitH]

theorem block_curl {B : Finset (Site n)} {f : Plane → ℝ}
    (hf : ∀ c ∈ B, StillAt f c 2) : Blocked B (curl n f) := by
  intro e he
  obtain ⟨c,hc,hd⟩ : ∃ c ∈ B, dist c e.1 ≤ 1 := by
    by_cases hu : e.1 ∈ B
    · exact ⟨e.1,hu,by simp⟩
    exact ⟨tip e,of_not_not (fun hv => he ⟨hu,hv⟩),dist_tip e⟩
  obtain ⟨v,hv,h⟩ := dist_lift (pick e.1) c
  rw [project_pick,dist_symm,sep_symm] at h
  obtain ⟨_,hl,hr⟩ := dual_ends e
  have h₁ := sep_tri v (pick e.1) (left e)
  have h₂ := sep_tri v (pick e.1) (right e)
  rw [curl_at,hf c hc v hv (left e) (by omega),hf c hc v hv (right e) (by omega),sub_self]

theorem integers_add {x s : Stream n} (h : IntegerFlow s) :
    IntegerFlow (x+s) ↔ IntegerFlow x := by
  constructor
  · intro hx i
    obtain ⟨u,hu⟩ := hx i
    obtain ⟨v,hv⟩ := h i
    exact ⟨u-v,by rw [Int.cast_sub,← hu,← hv,Pi.add_apply,add_sub_cancel_right]⟩
  intro hx i
  obtain ⟨u,hu⟩ := hx i
  obtain ⟨v,hv⟩ := h i
  exact ⟨u+v,by rw [Int.cast_add,← hu,← hv,Pi.add_apply]⟩

theorem condition_boundary (B : Finset (Site n)) (D : Site n → ℝ) :
    Boundary B (condition B D) := by
  rintro f ⟨p,hf⟩ hi hb x
  have he : IntegerFlow (curl n f) := by
    intro e
    obtain ⟨u,hu⟩ := hi (left e)
    obtain ⟨v,hv⟩ := hi (right e)
    exact ⟨u-v,by rw [curl_at,hu,hv,Int.cast_sub]⟩
  have hd : Charges D (x+curl n f) ↔ Charges D x := by
    simp only [Charges,map_add,source_curl hf,add_zero]
  have hg : Blocked B (x+curl n f) ↔ Blocked B x := by
    have h := block_curl hb
    refine forall_congr' fun e => forall_congr' fun h' => ?_
    rw [Pi.add_apply,h e h',add_zero]
  rw [condition,condition,integers_add he,hd,hg]

theorem condition_support (B : Finset (Site n)) (D : Site n → ℝ)
    (w : Stream n → ℝ) :
    Function.support (fun x => w x*condition B D x) ⊆ Set.range realFlow := by
  intro x hx
  have h : IntegerFlow x := by
    by_contra he
    apply hx
    simp [condition,bit,he]
  choose z hz using h
  exact ⟨z,funext fun i => (hz i).symm⟩

end QXY.Ray
