module

public import QXY.LocalPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical factors only use clocks incident to the given site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m n d : ℕ} {x : Site n} {a : Arc n} {s t : Script n d}

def atSlot (m : ℕ) (x : Site n) (s : Script n d) (v : ℝ) (a : Arc n) (r : Slot d) :=
  ∏ i : Fin r.1, unitAt m x a (v + before x s ⟨stamp r i,a,i.val⟩)

def path (m : ℕ) (x : Site n) (s : Script n d) (v : ℝ) :=
  ∏ a, atSlot m x s v a (s a)

theorem atSlot_nn (m : ℕ) (x : Site n) (s : Script n d) (v : ℝ) (a : Arc n) (r : Slot d) :
    0 ≤ atSlot m x s v a r :=
  prod_nonneg fun _ _ => unit_nn ..

theorem path_nn (m : ℕ) (x : Site n) (s : Script n d) (v : ℝ) : 0 ≤ path m x s v :=
  prod_nonneg fun _ _ => atSlot_nn ..

theorem path_le (m : ℕ) (x : Site n) (s : Script n d) (v : ℝ) : path m x s v ≤ 1 :=
  prod_le_one₀ (fun _ _ => atSlot_nn ..) fun _ _ =>
    prod_le_one₀ (fun _ _ => unit_nn ..) (fun _ _ => unit_le ..)

def Agree (x : Site n) (s t : Script n d) := ∀ a, hit x a → s a = t a

theorem jump_zero (h : ¬hit x a) : jump x a = 0 := by
  rw [jump,bit_false (fun he => h (.inl he)),bit_false (fun he => h (.inr he)),sub_zero]

theorem before_congr (h : Agree x s t) (u : Event (Arc n)) : before x s u = before x t u := by
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : hit x a
  · rw [h a ha]
  rw [jump_zero ha,zero_mul,zero_mul]

theorem path_congr (m : ℕ) (v : ℝ) (h : Agree x s t) : path m x s v = path m x t v := by
  refine prod_congr rfl fun a _ => ?_
  by_cases ha : hit x a
  · rw [h a ha]
    simp only [atSlot,before_congr h]
  simp [atSlot,unitAt,ha]

def normal (m : ℕ) (x : Site n) (s : Script n d) :=
  ((timeList s).map fun u => sizeAt m x u.label).prod

theorem local_factor (m : ℕ) (x : Site n) (s : Script n d) (v b : ℝ) :
    localValue m x (timeList s) v b =
      normal m x s * path m x s v * bit (v + delta x s = b) := by
  rw [localValue,List.prod_map_mul,shiftBy_script]
  simp only [prior_script,normal,timeList_prod,toEvent,path,atSlot]

theorem sizeAt_prod (m : ℕ) (a : Arc n) : (∏ x, sizeAt m x a) = cap m ^ 2 := by
  have he (x : Site n) : sizeAt m x a =
      (if src a = x then cap m else 1) * (if dst a = x then cap m else 1) := by
    by_cases h : x = src a
    · subst x
      simp [sizeAt,hit,(src_ne_dst a).symm]
    by_cases g : x = dst a
    · subst x
      simp [sizeAt,hit,src_ne_dst a]
    simp [sizeAt,hit,h,g,Ne.symm h,Ne.symm g]
  simp only [he,prod_mul_distrib,Fintype.prod_ite_eq,sq]

theorem normal_prod (m : ℕ) (s : Script n d) :
    (∏ x, normal m x s) = (cap m ^ 2) ^ (reading s).length := by
  have he (x : Site n) : normal m x s = factor (sizeAt m x) (reading s) := by
    simp [normal,factor,reading,Function.comp_def]
  simp only [he]
  generalize reading s = l
  induction l with
  | nil => simp [factor]
  | cons a l ih =>
    change (∏ x, sizeAt m x a * factor (sizeAt m x) l) = _
    rw [prod_mul_distrib,ih,sizeAt_prod,List.length_cons,pow_succ' (cap m ^ 2) l.length]

def Fits (σ τ : State m n) (s : Script n d) :=
  ∀ x, ((σ x).val:ℝ) + delta x s = (τ x).val

def physical (σ τ : State m n) (s : Script n d) :=
  (∏ x, path m x s (σ x).val) * bit (Fits σ τ s)

theorem chain_entry (σ τ : State m n) (s : Script n d) :
    chain m (reading s) σ τ = (cap m ^ 2) ^ (reading s).length * physical σ τ s := by
  rw [chain_tensor,tensor,Matrix.of_apply]
  simp only [reading,local_read _ (timeList_strict s),local_factor,prod_mul_distrib,
    normal_prod,physical,Fits,bit_all,mul_assoc]

end QXY.Ray
