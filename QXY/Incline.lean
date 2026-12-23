module

public import QXY.Shorten
public import QXY.Pulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A height with unit increment on the cover and bounded cost on the square torus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray
variable {n : ℕ} {i : Scale}

def runValue (r : Metric n i) (x : Plane) (z : ℤ) :=
  ∃ y t, r.trip x y t ∧ y.2 + 3*(t:ℤ) = z

theorem rise_exists (hi : i.D ≤ 3) (r : Metric n i) (x : Plane) :
    ∃ z, runValue r x z ∧ ∀ w, runValue r x w → z ≤ w := by
  refine Int.exists_least_of_bdd ⟨x.2 - (i.B:ℤ),?_⟩ ⟨_,x,0,r.here x,rfl⟩
  rintro z ⟨y,t,hy,rfl⟩
  have h : sep x y ≤ 3*t+i.B := by
    exact_mod_cast (show (sep x y:ℝ) ≤ 3*(t:ℝ)+i.B from (r.bound hy).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)) _))
  unfold sep at h
  omega

def rise (hi : i.D ≤ 3) (r : Metric n i) (x : Plane) := (rise_exists hi r x).choose

variable {r : Metric n i} {x y : Plane} {t : ℕ}

theorem rise_le (hi : i.D ≤ 3) (h : r.trip x y t) : rise hi r x ≤ rise hi r y + 3*(t:ℤ) := by
  obtain ⟨z,u,hz,he⟩ := (rise_exists hi r y).choose_spec.1
  refine (rise_exists hi r x).choose_spec.2 _ ⟨z,_,r.chain h hz,?_⟩
  change z.2 + 3*(u:ℤ) = rise hi r y at he
  omega

theorem rise_move_le (hi : i.D ≤ 3) (r : Metric n i) (x : Plane) {v : Plane} (hv : project n v = 0) :
    rise hi r (x+v) ≤ rise hi r x + v.2 := by
  obtain ⟨z,u,hz,he⟩ := (rise_exists hi r x).choose_spec.1
  refine (rise_exists hi r (x+v)).choose_spec.2 _ ⟨_,u,r.move hv hz,?_⟩
  change z.2 + 3*(u:ℤ) = rise hi r x at he
  rw [Prod.snd_add]
  omega

theorem rise_move (hi : i.D ≤ 3) (r : Metric n i) (x : Plane) {v : Plane} (hv : project n v = 0) :
    rise hi r (x+v) = rise hi r x + v.2 := by
  apply le_antisymm (rise_move_le hi r x hv)
  have hh := rise_move_le hi r (x+v) (show project n (-v) = 0 by rw [map_neg,hv,neg_zero])
  rw [add_neg_cancel_right,Prod.snd_neg] at hh
  omega

def incline (hi : i.D ≤ 3) (r : Metric n i) (x : Plane) := (rise hi r x : ℝ) / side n

theorem incline_flat (hi : i.D ≤ 3) (r : Metric n i) : Level r (incline hi r) := by
  intro x y h k
  have h₁ := rise_le hi h
  have h₂ := rise_le hi k
  rw [incline,incline,show rise hi r x = rise hi r y by omega]

theorem incline_grid (hi : i.D ≤ 3) (r : Metric n i) : Grid (side n) (incline hi r) :=
  fun x => ⟨rise hi r x,rfl⟩

theorem incline_lifted (hi : i.D ≤ 3) (r : Metric n i) : Lifted n 1 (incline hi r) := by
  intro x u hu
  rw [incline,incline,rise_move hi r x hu,Int.cast_add,add_div,Int.cast_one,one_mul]

theorem incline_step (hi : i.D ≤ 3) (r : Metric n i) (x y : Plane) (h : sep x y ≤ 1) :
    |incline hi r x - incline hi r y| ≤ (3:ℝ)/side n := by
  have h₁ := rise_le hi (r.direct x y)
  have h₂ := rise_le hi (r.direct y x)
  rw [sep_symm] at h₂
  rw [incline,incline,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (side n:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (show |rise hi r x - rise hi r y| ≤ 3 by rw [abs_le]; constructor <;> omega)) (Nat.cast_nonneg _)


theorem incline_energy (hi : i.D ≤ 3) (s : Metric n i) : energy (curl n (incline hi s)) ≤ 18 := by
  refine (energy_cost _ (s := univ) (fun _ _ => mem_univ _)
    (fun e => incline_step hi s _ _ (dual_ends e).1)).trans ?_
  rw [card_univ,card_bond]
  have hn : (0:ℝ) < side n := by unfold side; positivity
  push_cast
  field_simp
  norm_num

end QXY.Rough
