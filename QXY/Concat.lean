module

public import QXY.Terms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Join two words on any alphabet by summing over every possible split at the binomial weights. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

abbrev Tape (α : Type) := (l : ℕ) × (Fin l → α)

variable {α : Type}

def decodeTape (t : Tape α) := List.ofFn t.2

theorem poisson_convolution (c a : ℝ) (l : ℕ) :
    (∑ j ∈ range (l+1), poisson c j * poisson a (l-j)) = poisson (c+a) l := by
  conv_rhs => unfold poisson; rw [add_pow,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.cast_choose ℝ h,poisson,poisson]
  have hp : 0 < (l.factorial:ℝ) := by positivity
  field_simp

def stitch (z : Tape α × Tape α) := decodeTape z.1 ++ decodeTape z.2
def cutAt (u : List (α)) (k : ℕ) : Tape α × Tape α :=
  (List.equivSigmaTuple (u.take k),List.equivSigmaTuple (u.drop k))

theorem decodeTape_eq (t : Tape α) : decodeTape t = List.equivSigmaTuple.symm t := rfl

theorem first_cut (u : List (α)) (k : ℕ) : (cutAt u k).1.1 = min k u.length :=
  List.length_take

theorem last_cut (u : List (α)) (k : ℕ) : (cutAt u k).2.1 = u.length-k :=
  List.length_drop

theorem cut_inj (u : List (α)) :
    Set.InjOn (cutAt u) (range (u.length+1) : Finset ℕ) := by
  intro j hj k hk he
  have ht := congrArg (fun z : Tape α × Tape α => z.1.1) he
  rw [first_cut,first_cut,min_eq_left (Nat.le_of_lt_succ (mem_range.mp hj)),
    min_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))] at ht
  exact ht

theorem join_cut (u : List (α)) (k : ℕ) : stitch (cutAt u k) = u := by
  simp only [stitch,decodeTape_eq,cutAt,Equiv.symm_apply_apply,List.take_append_drop]

theorem cut_join (z : Tape α × Tape α) : cutAt (stitch z) z.1.1 = z := by
  have h : z.1.1 = (decodeTape z.1).length := by simp [decodeTape]
  rw [h,cutAt,stitch,List.take_left,List.drop_left,decodeTape_eq,decodeTape_eq]
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def splitTime (c a : ℝ) (z : Tape α × Tape α) := poisson c z.1.1 * poisson a z.2.1

theorem stitch_push (c a : ℝ) (α : Type) : Push (splitTime (α := α) c a) stitch
    (fun u => poisson (c+a) u.length) := by
  intro u
  let s := (range (u.length+1)).image (cutAt u)
  let f := fun z => splitTime c a z * bit (stitch z = u)
  have hf : ∀ z ∉ s, f z = 0 := by
    intro z hz
    have he : stitch z ≠ u := by
      rintro rfl
      apply hz
      refine mem_image.mpr ⟨z.1.1,mem_range.mpr ?_,cut_join z⟩
      simp [stitch,decodeTape]
    simp [f,bit_false he]
  have hs : (∑ z ∈ s, f z) = poisson (c+a) u.length := by
    unfold s
    rw [sum_image (cut_inj u),
      ← poisson_convolution]
    refine sum_congr rfl fun k hk => ?_
    unfold f
    rw [bit_true (join_cut ..),mul_one,splitTime,first_cut,last_cut,
      min_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))]
  change HasSum f (poisson (c+a) u.length)
  rw [← hs]; exact hasSum_sum_of_ne_finset_zero hf

end QXY.Ray
