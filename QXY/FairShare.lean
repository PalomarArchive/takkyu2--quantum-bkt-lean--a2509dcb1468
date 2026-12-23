module

public import QXY.LevelBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Single-site averaging of marked subsets at fixed clock times. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Polar

variable {m n d : ℕ} {x : Site n} {σ τ : State m n}

theorem fair_const {I : Type} (S : Finset I) (a : ℝ) :
    fair S (fun _ => a) = a := by
  rw [fair,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_assoc,← mul_pow,show (1/2:ℝ)*2=1 by norm_num,one_pow,one_mul]

theorem fair_add {I : Type} (S : Finset I) (f g : Finset I → ℝ) :
    fair S (fun A => f A + g A) = fair S f + fair S g := by
  rw [fair,fair,fair,sum_add_distrib,mul_add]

def raw (σ τ : State m n) (x : Site n) (E A : Finset (Moment n)) :=
  let F := phase σ τ x
  F.weight E - (rowAt σ τ x).matchFactor F E * (rowAt σ τ x).mean F E + (rowAt σ τ x).matchFactor F E * (rowAt σ τ x).note F A

theorem raw_avg (σ τ : State m n) (x : Site n) (E : Finset (Moment n)) :
    fair E (raw σ τ x E) = (phase σ τ x).weight E := by
  unfold raw
  dsimp only
  rw [fair_add,fair_const,fair_scalar]
  exact sub_add_cancel ..

theorem raw_nn (σ τ : State m n) (x : Site n) (E A : Finset (Moment n)) :
    0 ≤ raw σ τ x E A :=
  add_nonneg (sub_nonneg.mpr (fraction_safe (phase_nn ..) _))
    (mul_nonneg (Exposure.factor_nn ..) (Exposure.note_nn ..))

theorem raw_le (σ τ : State m n) (x : Site n) (E A : Finset (Moment n)) :
    raw σ τ x E A ≤ 1+(3/2:ℝ)^800 :=
  add_le_add ((sub_le_self _ (mul_nonneg (Exposure.factor_nn ..) (Exposure.mean_nn ..))).trans
    (phase_le ..)) (Exposure.factor_cap ..)

theorem raw_over (σ τ : State m n) (x : Site n) (E A : Finset (Moment n))
    (he : (rowAt σ τ x).mean (phase σ τ x) E ≤ (phase σ τ x).weight E) :
    (rowAt σ τ x).note (phase σ τ x) A ≤ raw σ τ x E A :=
  (le_mul_of_one_le_left (Exposure.note_nn ..) (fraction_ge he)).trans
    (le_add_of_nonneg_left (sub_nonneg.mpr (fraction_safe (phase_nn ..) _)))

theorem factor_close {E : Finset (Moment n)} (hc : InsideMeter σ τ x) (hm : Tall m)
    {d : ℝ} (hb : lossAt σ τ x E.card ≤ d) (hd : d ≤ 1/2) :
    (rowAt σ τ x).matchFactor (phase σ τ x) E *
      (rowAt σ τ x).mean (phase σ τ x) E = (phase σ τ x).weight E ∧
    (1-d)*(rowAt σ τ x).matchFactor (phase σ τ x) E ≤ 1 := by
  apply fraction_close (phase_nn ..) _ ((lossAt_nn ..).trans hb) hd
  rw [Exposure.mean_eq (hc.box hm)]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hb _) (phase_nn ..)).trans
    ((hc.box hm).lower _)

theorem raw_small {E : Finset (Moment n)} (A : Finset (Moment n))
    (hc : InsideMeter σ τ x) (hm : Tall m) {u : ℝ} (hs : lossAt σ τ x E.card ≤ u)
    (he : u ≤ 1/2) :
    (1-u)*raw σ τ x E A ≤ (rowAt σ τ x).note (phase σ τ x) A := by
  obtain ⟨hh,hg⟩ := factor_close hc hm hs he
  simp only [raw,hh,sub_self,zero_add,← mul_assoc (1-u)]
  exact mul_le_of_le_one_left (Exposure.note_nn ..) hg

end QXY.Mark
