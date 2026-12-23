module

public import QXY.ClockExpenses
public import QXY.AlignedError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The selected time sets have the visibility required by the Poisson certificate. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}

def Guarded (w : Slot d) :=
  w.1 ≤ d → ∀ i < w.1-16, ∀ b, visits (fence d (centerCount w.1) (i+1) b) w.2 < i+17

def timed (w : Slot d) := if w.1 ≤ 65 then Guarded w else Aligned w

set_option maxHeartbeats 550000 in
theorem guarded_mass (hk : 17 ≤ k) (hu : k ≤ 65) (d : ℕ) :
    1-1/(saving k:ℝ) ≤ uniform (Times d k) (fun z => bit (Guarded (d := d) ⟨k,z⟩)) := by
  let A := uniform (Times d k)
  by_cases hd : k ≤ d
  · have he (z : Times d k) : 1 ≤ bit (Guarded (d := d) ⟨k,z⟩) +
        ∑ i : Fin (k-16), ∑ b, failed d k i.val b z := by
      have hp (i : Fin (k-16)) : 0 ≤ ∑ b, failed d k i.val b z :=
        sum_nonneg fun _ _ => bit_nn _
      by_cases h : Guarded (d := d) ⟨k,z⟩
      · rw [bit_true h]
        exact le_add_of_nonneg_right (sum_nonneg fun i _ => hp i)
      rw [bit_false h,zero_add]
      unfold Guarded at h
      push Not at h
      obtain ⟨_,j,hj,b,hb⟩ := h
      let i : Fin (k-16) := ⟨j,hj⟩
      refine le_trans ?_ (single_le_sum (s:=univ) (f:=fun i : Fin (k-16) => ∑ b, failed d k i.val b z)
        (fun i _ => hp i) (mem_univ i))
      refine le_trans ?_ (single_le_sum (s:=univ) (f:=fun b => failed d k i.val b z)
        (fun _ _ => bit_nn _) (mem_univ b))
      exact (bit_true (not_lt.mpr hb)).ge
    have h := A.mono he
    simp only [Mean.const,Mean.add,Mean.total] at h
    have h₂ := sum_le_sum (s:=univ) fun (i : Fin (k-16)) _ => sum_le_sum (s:=univ) fun b _ =>
      miss hk hu hd i.isLt b
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Fintype.card_bool,
      Nat.cast_ofNat] at h₂
    have he' : (↑(k-16:ℕ):ℝ)*(2*(1/(divisor k:ℝ))) = 1/(saving k:ℝ) := by
      have ha : 0 < k-16 := by omega
      have hb := saving_pos k
      rw [divisor,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    rw [he'] at h₂
    unfold A at h
    linarith only [h,h₂]
  have hg (v : Times d k) : bit (Guarded (d := d) ⟨k,v⟩) = 1 := bit_true (fun hh => (hd hh).elim)
  rw [show (fun z : Times d k => bit (Guarded (d := d) ⟨k,z⟩)) = fun _ => 1 from funext hg,
    Mean.const]
  exact sub_le_self _ (by positivity)

theorem early_open (hk : w.1 ≤ 16) : timed w := by
  rw [timed,ite_eq_left (by omega)]
  intro _ i hi
  omega

end QXY.Mosaic
