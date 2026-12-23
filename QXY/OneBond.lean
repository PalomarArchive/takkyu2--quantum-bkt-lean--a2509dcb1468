module

public import QXY.TimeCompare
public import QXY.ClosedRoute
import Mathlib.Tactic.Positivity

/-! A neighborhood-independent insertion of one directed jump. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {m n : ℕ} {c : ℝ} {P : Finset (Site n)} {a : Arc n}

theorem reserve_hop (hc : 0 ≤ c) (m : ℕ) (h : src a ∈ P) :
    EntryLE (outside m P c + c • hop m a) (kinetic m n c) := by
  intro i j
  rw [Matrix.add_apply,kinetic,outside,gen,gen,Matrix.sum_apply,Matrix.sum_apply,
    ← sum_erase_add _ _ (mem_univ a), ← sum_erase_add _ (fun e => (c • hop m e) i j) (mem_univ a)]
  rw [show inside Pᶜ c a = 0 by simp [inside,h],zero_smul,Matrix.zero_apply,add_zero]
  exact add_le_add_left (sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_right (inside_le _ hc e) (hop_nn m e i j)) _

theorem insert_hop (hc : 0 ≤ c) (m : ℕ) (h : src a ∈ P) (g : dst a ∈ P) :
    EntryLE (rest m P c * (c • hop m a)) (evol m n c) := by
  have hB := (hop_nn m a).smul hc
  have hA := outside_nn hc m P
  have he := (reserve_hop hc m h).heat (hA.add hB) (gen_nn (fun _ => hc) m)
  have ha := real_hop_supported (P := (· ∈ P)) m h g
  have ht : Commute (outside m P c) (c • hop m a) :=
    (show Commute (outside m P c) (hop m a) from
      (separate (fun y => by simp; tauto) (gen_supported Pᶜ m c) ha).1).smul_right c
  rw [Matrix.exp_add_of_commute _ _ ht] at he
  have hm : EntryLE (c • hop m a) (exp (c • hop m a)) := by
    intro i j
    simpa using hB.term i j 1
  exact ((EntryLE.refl _).mul hm hA.heat hB).trans he

def ends (a : Arc n) : Finset (Site n) := {src a, dst a}

theorem ends_card (a : Arc n) : (ends a).card = 2 := by simp [ends,src_ne_dst]

theorem back_forth (m : ℕ) (a : Arc n) :
    (Fintype.card (State m n) : ℝ) ≤
      (hop m a * hop m (rev a)).trace * ((m:ℝ)+2)^2 := by
  have h := closed_route (P := ends a) (u := [a,rev a])
    (by simp [src_ne_dst]) (by simp [(src_ne_dst a).symm])
    (fun x => by simp [ends]) (fun x => by simp [ends,or_comm]) m
  simpa [chain,ends_card] using h

theorem rest_pair_floor (hc : 0 ≤ c) (m : ℕ) (a : Arc n) :
    (rest m (ends a) c).trace ≤
      (rest m (ends a) c * (hop m a * hop m (rev a))).trace * ((m:ℝ)+2)^2 := by
  have h₁ := real_hop_supported (P := (· ∈ ends a)) m
    (a := a) (by simp [ends]) (by simp [ends])
  have h₂ := real_hop_supported (P := (· ∈ ends a)) m
    (a := rev a) (by simp [ends]) (by simp [ends])
  have he := (separate (fun y => by simp; tauto)
    (supported_exp (gen_supported (ends a)ᶜ m c)) (supported_mul h₁ h₂)).2
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card (State m n) by positivity)
  rw [mul_right_comm _ (_^2),show (rest m (ends a) c * _).trace * _ = _ from he]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (back_forth m a) (outside_nn hc m (ends a)).heat.trace

end QXY
