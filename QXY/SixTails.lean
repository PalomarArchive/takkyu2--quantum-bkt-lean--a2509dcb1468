module

public import QXY.GridFence
public import QXY.StaggerError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform two-sided screen for medium counts. The screen is free on an evenly spaced slot. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray
variable {d k a j : ℕ} {s : Slot d}

def Screen (s : Slot d) := s.1 ≤ d → ∀ j, 1 ≤ j → j ≤ 3 →
  ∀ b, Runs (band d j b) s.2 j

def roomMid (d k : ℕ) := uniform (Times d k) (fun v => bit (Screen (d := d) ⟨k,v⟩))

def cushion : ℝ := 1-1/100000000000

theorem cushion_pos : 0 < cushion := by norm_num [cushion]
theorem cushion_le : cushion ≤ 1 := by norm_num [cushion]

theorem screen_mass (hk : 43 ≤ k) (hu : k ≤ 64) (d : ℕ) :
    cushion ≤ roomMid d k := by
  let A := uniform (Times d k)
  let u (i : Fin 3) (b : Bool) (v : Times d k) :=
    bit (¬Runs (band d (i.val+1) b) v (i.val+1))
  by_cases hd : k ≤ d
  · have he (v : Times d k) : 1 ≤ bit (Screen (d := d) ⟨k,v⟩) +
        ∑ i : Fin 3, ∑ b, u i b v := by
      have hp (i : Fin 3) : 0 ≤ ∑ b, u i b v := sum_nonneg fun _ _ => bit_nn _
      by_cases h : Screen (d := d) ⟨k,v⟩
      · rw [bit_true h]
        exact le_add_of_nonneg_right (sum_nonneg fun i _ => hp i)
      rw [bit_false h,zero_add]
      unfold Screen at h
      push Not at h
      obtain ⟨_,j,hj,hj',b,hb⟩ := h
      let i : Fin 3 := ⟨j-1,by omega⟩
      refine le_trans ?_ (single_le_sum (s:=univ) (f:=fun i => ∑ b, u i b v) (fun a _ => hp a)
        (mem_univ i))
      refine le_trans ?_ (single_le_sum (s:=univ) (f:=fun b => u i b v) (fun _ _ => bit_nn _)
        (mem_univ b))
      dsimp only [u]
      rw [show i.val+1 = j by unfold i; dsimp; omega,bit_true hb]
    have h := A.mono he
    simp only [Mean.const,Mean.add,Mean.total] at h
    have h₁ (i : Fin 3) (b : Bool) : A (u i b) ≤ 1/1000000000000 :=
      run_bound (by omega) hk hu (by omega) (by omega) b
    have h₂ := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun b _ => h₁ i b
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Fintype.card_bool,
      Nat.cast_ofNat] at h₂
    unfold cushion roomMid
    unfold A at *
    linarith only [h,h₂]
  have hg (v : Times d k) : bit (Screen (d := d) ⟨k,v⟩) = 1 := bit_true (fun hh => (hd hh).elim)
  rw [roomMid,show (fun v : Times d k => bit (Screen (d := d) ⟨k,v⟩)) = fun _ => 1 from funext hg,
    Mean.const]
  exact cushion_le

end QXY.Mark
