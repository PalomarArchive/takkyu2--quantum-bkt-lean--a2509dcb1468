module

public import QXY.Cut
import Mathlib.Tactic.Positivity

/-! All temporal permutations of a straight non-contractible cycle. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

variable {n : ℕ}

def axisPoint (i : Bool) (z : Coord n) : Site n := if i then (0,z) else (z,0)

theorem axis_coord (i : Bool) (z : Coord n) : coord i (axisPoint i z) = z := by
  cases i <;> rfl

theorem axis_inj (i : Bool) : Function.Injective (axisPoint (n := n) i) :=
  Function.LeftInverse.injective (g := coord i) (axis_coord i)

def axisRow (n : ℕ) (i : Bool) := univ.image (axisPoint (n := n) i)

theorem row_card (n : ℕ) (i : Bool) : (axisRow n i).card = side n := by
  rw [axisRow, card_image_of_injective _ (axis_inj i), card_univ, ZMod.card]

abbrev OrderRow (n : ℕ) := Equiv.Perm (Fin (side n))

def visit (σ : OrderRow n) : Fin (side n) ≃ Coord n :=
  σ.trans (ZMod.finEquiv _).toEquiv

def rowSeq (i : Bool) (σ : OrderRow n) (k : Fin (side n)) : Arc n :=
  ((axisPoint i (visit σ k), i), false)

theorem row_src (i : Bool) (σ : OrderRow n) (k : Fin (side n)) :
    src (rowSeq i σ k) = axisPoint i (visit σ k) := rfl

theorem row_dst (i : Bool) (σ : OrderRow n) (k : Fin (side n)) :
    dst (rowSeq i σ k) = axisPoint i (visit σ k + 1) := by
  cases i <;> simp [dst, rowSeq, axisPoint, tip, step]

theorem row_inj (i : Bool) : Function.Injective (rowSeq (n := n) i) := by
  intro σ τ h
  ext k : 1
  have e := congrArg src (congrFun h k)
  rw [row_src, row_src] at e
  exact (ZMod.finEquiv (side n)).injective (axis_inj i e)

def rowWord (i : Bool) (σ : OrderRow n) := List.ofFn (rowSeq i σ)

theorem row_ends (i : Bool) (e : Fin (side n) ≃ Coord n) (f : Arc n → Site n) (σ : OrderRow n)
    (h : ∀ k, f (rowSeq i σ k) = axisPoint i (e k)) :
    ((rowWord i σ).map f).Nodup ∧ (∀ x, x ∈ (rowWord i σ).map f ↔ x ∈ axisRow n i) := by
  rw [rowWord, List.map_ofFn, List.nodup_ofFn]
  simp only [Function.comp_def, h]
  refine ⟨(axis_inj i).comp e.injective, fun x => ?_⟩
  simp only [List.mem_ofFn, axisRow, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨k,hk⟩ => ⟨e k,hk⟩, fun ⟨z,hz⟩ => ⟨e.symm z, by rw [e.apply_symm_apply,hz]⟩⟩

theorem row_factor (i : Bool) (σ : OrderRow n) (c : ℝ) :
    factor (inside (axisRow n i) c) (rowWord i σ) = c ^ side n := by
  have he : ((rowWord i σ).map (inside (axisRow n i) c)) =
      ((rowWord i σ).map (fun _ => c)) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
    rw [inside, ite_eq_left]
    rw [row_src, row_dst]
    exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  rw [factor, he, ← factor, factor_const, rowWord, List.length_ofFn]

theorem row_wind (i : Bool) (σ : OrderRow n) : wind i (rowWord i σ) = 1 := by
  let f (z : Coord n) : ℤ := if z.val + 1 = side n then 1 else 0
  have h : cross i ∘ rowSeq i σ = f ∘ visit σ := by
    funext k
    simp [Function.comp, cross, rowSeq, axis_coord, f]
  rw [wind, rowWord, List.map_ofFn, h, List.sum_ofFn, Function.comp_def, Equiv.sum_comp (visit σ) f,
    sum_eq_single_of_mem (-1) (mem_univ _)]
  · simp [f, side, ZMod.val_neg_one]
  intro z _ hz
  apply ite_eq_right
  intro he
  apply hz
  apply ZMod.val_injective
  rw [show (-1 : Coord n).val = n+3 from ZMod.val_neg_one _]
  unfold side at he
  omega

end QXY
