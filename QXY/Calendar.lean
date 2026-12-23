module

public import QXY.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read a raw and a marked word at their common distinct timestamps. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {m n d : ℕ} {x : Site n} {σ τ : State m n}

variable {l : ℕ} {t : Times d l}

section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem recorded (u : Fin l → I) (t : Times d l) :
    events (record u t) = univ.image (labeled u t) := by
  refine (image_subset_iff.mpr fun j _ => ?_).antisymm (image_subset_iff.mpr fun i _ =>
    mem_image.mpr ⟨occurrences u i,mem_univ _,rfl⟩)
  obtain ⟨i,rfl⟩ := (occurrences u).surjective j
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem clock_inj (ht : Function.Injective t) :
    Function.Injective (fun i => ((t i).val:ℝ) / ticks d) := by
  intro i j he
  have h := NeZero.ne (ticks d)
  have he' := (div_left_inj₀ (show (ticks d:ℝ) ≠ 0 by exact_mod_cast h)).mp he
  exact ht (Fin.ext (by exact_mod_cast he'))

theorem time_separate (u : Fin l → I) (hd : l ≤ d) (ht : Function.Injective t) :
    Separate (record u t) := by
  unfold Separate
  rw [recorded]
  intro a ha b hb he
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show a ∈ univ.image (labeled u t) from ha)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (show b ∈ univ.image (labeled u t) from hb)
  rw [primary_time _ _ hd,primary_time _ _ hd] at he
  rw [clock_inj ht he]

end

def momentAt (u : Fin l → Arc n) (t : Times d l) (i : Fin l) : Moment n :=
  (((t i).val:ℝ) / ticks d,u i)

def coated (u : Fin l → Arc n) (χ : Fin l → Tint) (i : Fin l) : TypeArc n := (u i,χ i)

theorem moment_inj (u : Fin l → Arc n) (ht : Function.Injective t) :
    Function.Injective (momentAt u t) :=
  fun _ _ he => clock_inj ht (congrArg Prod.fst he)

theorem color_book (u : Fin l → Arc n) (χ : Fin l → Tint) (hd : l ≤ d)
    (ht : Function.Injective t) : book (record (coated u χ) t) = reading (record u t) := by
  obtain ⟨e,he⟩ := rank_times t ht
  rw [book,ranked_reading _ _ hd e he,ranked_reading _ _ hd e he,List.map_ofFn]
  rfl

theorem raw_cloud (u : Fin l → Arc n) (hd : l ≤ d) :
    cloud id (record u t) = univ.image (momentAt u t) := by
  rw [cloud,recorded,image_image]
  exact image_congr fun i _ => Prod.ext (primary_time _ _ hd i) rfl

theorem color_spot (u : Fin l → Arc n) (χ : Fin l → Tint) (hd : l ≤ d) (x : Site n) :
    spot x (record (coated u χ) t) = inc x (univ.image (momentAt u t)) := by
  rw [spot,cloud,recorded,image_image]
  exact congrArg (inc x) (image_congr fun i _ => Prod.ext (primary_time _ _ hd i) rfl)

end QXY.Mark
