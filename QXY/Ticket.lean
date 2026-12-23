module

public import QXY.History
public import QXY.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separated requests at different levels and one-step replacement by earlier witnesses. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

abbrev Request (n : ℕ) := ℕ × Site n

variable {n j : ℕ}

def apart (a b : Request n) := reach a.1 + reach b.1 < dist a.2 b.2

theorem apart.symm {a b : Request n} (h : apart a b) : apart b a := by
  rw [apart,add_comm,dist_symm]
  exact h

def inside (a b : Request n) := dist a.2 b.2 + reach b.1 ≤ reach a.1

theorem apart.move {a b c : Request n} (h : apart a c) (hi : inside a b) :
    apart b c := by
  have := dist_tri a.2 b.2 c.2
  unfold inside at hi
  unfold apart at *
  omega

def ringSites (j : ℕ) (x : Site n) :=
  (disk x (horizon j)).filter (fun y => radius j < dist x y)

theorem ring_size (j : ℕ) (x : Site n) :
    (ringSites j x).card ≤ (2*horizon j+1)^2 :=
  (card_filter_le ..).trans (disk_card ..)

theorem back (j : ℕ) (x : Site n) : inside (j+1,x) (j,x) := by
  simp [inside,reach_mono (Nat.le_succ j)]

theorem fork {x y : Site n} (h : y ∈ ringSites j x) :
    inside (j+1,x) (lag j,x) ∧ inside (j+1,x) (lag j,y) ∧
      apart (lag j,x) (lag j,y) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  have := mem_disk.mp h₁
  have := lag_separate j
  have := reach_plus j
  have := reach_mono (lag_le j)
  simp only [inside,apart,dist_self]
  omega

def seen (H : History n) (u : Request n) := bit (u.2 ∈ H u.1)

def request (H : History n) (Q : List (Request n)) :=
  (Q.map (seen H)).prod

def payment (Q : List (Request n)) := (Q.map (fun x => price x.1)).prod

def offspring (j : ℕ) (H : History n) (x : Site n) :=
  rare*seen H (j,x) +
    ∑ y ∈ ringSites j x, seen H (lag j,x)*seen H (lag j,y)

def ticket (j : ℕ) (H : History n) (a : Request n) :=
  if a.1 = j+1 then offspring j H a.2 else seen H a

def bundle (j : ℕ) (H : History n) (Q : List (Request n)) :=
  (Q.map (ticket j H)).prod

@[simp] theorem req_nil (H : History n) : request H [] = 1 := rfl
@[simp] theorem req_cons (H : History n) (a : Request n) (Q : List (Request n)) :
    request H (a::Q) = seen H a * request H Q := rfl
@[simp] theorem pay_nil : payment (n := n) [] = 1 := rfl
@[simp] theorem pay_cons (a : Request n) (Q : List (Request n)) :
    payment (a::Q) = price a.1 * payment Q := rfl
@[simp] theorem bundle_nil (j : ℕ) (H : History n) : bundle j H [] = 1 := rfl
@[simp] theorem bundle_cons (j : ℕ) (H : History n) (a : Request n) (Q : List (Request n)) :
    bundle j H (a::Q) = ticket j H a * bundle j H Q := rfl

theorem req_nn (H : History n) (Q : List (Request n)) : 0 ≤ request H Q := by
  induction Q with
  | nil => exact zero_le_one
  | cons a Q ih => exact mul_nonneg (bit_nn _) ih

theorem pay_nn (Q : List (Request n)) : 0 ≤ payment Q := by
  induction Q with
  | nil => exact zero_le_one
  | cons a Q ih => exact mul_nonneg (price_pos _).le ih

theorem off_nn (H : History n) (j : ℕ) (x : Site n) : 0 ≤ offspring j H x :=
  add_nonneg (mul_nonneg rare_pos.le (bit_nn _))
    (sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _))

theorem pair_alternative (H : History n) (hh : Nest j H) {x : Site n}
    (hx : x ∈ H j) (hv : ¬vacant j (H j) x) : 1 ≤ offspring j H x := by
  unfold vacant at hv
  push Not at hv
  obtain ⟨y,hy,h₁,h₂⟩ := hv
  have h₃ : y ∈ ringSites j x := mem_filter.mpr ⟨mem_disk.mpr h₁,h₂⟩
  have hg := hh j le_rfl _ (lag_le j)
  refine le_add_of_nonneg_of_le (mul_nonneg rare_pos.le (bit_nn _)) ?_
  refine le_trans ?_ (single_le_sum (f := fun y => seen H (lag j,x)*seen H (lag j,y))
    (fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)) h₃)
  simp [seen,bit,hg hx,hg hy]

end QXY.Ray
