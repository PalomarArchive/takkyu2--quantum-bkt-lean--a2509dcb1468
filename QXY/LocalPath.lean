module

public import QXY.Amplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read a time ordered spin product from its row index to its column index. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m n d : ℕ}

abbrev Steps (n : ℕ) := List (Event (Arc n))

def shiftBy (x : Site n) (l : Steps n) := (l.map fun u => jump x u.label).sum

def prior (x : Site n) (l : Steps n) (u : Event (Arc n)) :=
  (l.map fun w => if w < u then jump x w.label else 0).sum

def localValue (m : ℕ) (x : Site n) (l : Steps n) (v b : ℝ) :=
  (l.map fun u => sizeAt m x u.label * unitAt m x u.label (v + prior x l u)).prod *
    bit (v + shiftBy x l = b)

variable {l : Steps n} {u : Event (Arc n)}

theorem prior_first (x : Site n) (h : ∀ w ∈ l, u < w) :
    prior x (u::l) u = 0 := by
  have he : l.map (fun w => if w < u then jump x w.label else 0) =
      l.map (fun _ => (0:ℝ)) := List.map_congr_left fun w hw => ite_eq_right (h w hw).not_gt
  simp [prior,he]

theorem value_cons (m : ℕ) (x : Site n) (h : ∀ w ∈ l, u < w) (v b : ℝ) :
    localValue m x (u::l) v b =
      sizeAt m x u.label * unitAt m x u.label v *
        localValue m x l (v+jump x u.label) b := by
  have he (w) (hw : w ∈ l) : v + prior x (u::l) w = v+jump x u.label + prior x l w := by
    simp [prior,h w hw,add_assoc]
  have hg : shiftBy x (u::l) = jump x u.label + shiftBy x l := rfl
  rw [localValue,localValue,List.map_cons,List.prod_cons,prior_first x h,add_zero,hg,
    ← add_assoc,mul_assoc]
  congr 2
  exact congrArg List.prod (List.map_congr_left fun w hw => by rw [he w hw])

theorem local_read (x : Site n) (hl : l.Pairwise (· < ·)) (r b : Digit m) :
    localWord m x (l.map Event.label) r b = localValue m x l r.val b.val := by
  induction l generalizing r with
  | nil =>
    simp [localWord,Matrix.one_apply,localValue,shiftBy,bit,Fin.ext_iff]
  | cons u l ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hl
    change (localHop m x u.label * localWord m x (l.map Event.label)) r b = _
    rw [Matrix.mul_apply,value_cons m x hh]
    simp only [ih ht]
    exact action x u.label r (fun v => localValue m x l v b.val)

variable {I : Type} [Fintype I]

@[to_additive]
theorem timeList_prod {M : Type} [CommMonoid M] (s : Schedule d I) (f : Event I → M) :
    ((timeList s).map f).prod = ∏ a, ∏ i : Fin (s a).1, f (toEvent s ⟨a,i⟩) := by
  rw [← List.prod_toFinset f (timeList_strict s).nodup,timeList,sort_toFinset,events,
    prod_image (toEvent_inj s).injOn,Fintype.prod_sigma]

abbrev Script (n d : ℕ) := Schedule d (Arc n)

def counts (s : Script n d) (a : Arc n) := (s a).1

def delta (x : Site n) (s : Script n d) := ∑ a, jump x a * counts s a

def before (x : Site n) (s : Script n d) (w : Event (Arc n)) :=
  ∑ a, jump x a * (earlier a (s a) w : ℝ)

theorem shiftBy_script (x : Site n) (s : Script n d) : shiftBy x (timeList s) = delta x s := by
  simp only [shiftBy,timeList_sum,toEvent,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    delta,counts,mul_comm]

theorem prior_script (x : Site n) (s : Script n d) (w : Event (Arc n)) :
    prior x (timeList s) w = before x s w := by
  rw [prior,timeList_sum,before]
  refine sum_congr rfl fun a _ => ?_
  rw [earlier,preceding,← sum_boole,mul_sum]
  simp only [toEvent,mul_ite,mul_one,mul_zero]
  refine sum_congr rfl fun i _ => ?_
  congr 1

theorem reading_sum {M : Type} [AddCommMonoid M] (s : Schedule d I) (f : I → M) :
    ((reading s).map f).sum = ∑ a, (s a).1 • f a := by
  rw [reading,List.map_map,timeList_sum]
  simp only [Function.comp_apply,toEvent,sum_const,card_univ,Fintype.card_fin]

end QXY.Ray
