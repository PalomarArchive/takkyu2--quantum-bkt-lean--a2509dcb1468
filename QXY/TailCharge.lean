module

public import QXY.TailLaw
public import QXY.RankBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact cutoff test at one length suffices for all subsequent lengths. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}

namespace Fund
variable {P : Budget} {H : Fund P} {D L : ℕ} {h p v : ℝ} {e t : I → ℝ}

structure Check (H : Fund P) (a h p v : ℝ) (D L : ℕ) : Prop where
  valid : Band a h H.u P.K P.N D
  at_least : P.K ≤ L
  at_most : L ≤ D
  transfer : H.ratio L D ≤ p
  vacant : H.u ≤ v
  ratio_step : (D:ℝ)*H.u ≤ (D-(P.K:ℝ))*v
  ranks : SlopeFloor a h v D 0 p

theorem Check.nonneg (hc : H.Check a h p v D L) : 0 ≤ p := by
  refine le_trans ?_ hc.transfer
  have := H.blank
  unfold ratio
  positivity

theorem Check.next (hc : H.Check a h p v D L) (k : ℕ) (hk : D < k) :
    (k:ℝ)*H.u*(p*v^(k-1-D)) ≤ (k-(P.K:ℝ))*(p*v^(k-D)) := by
  have he : (D:ℝ) ≤ k := by exact_mod_cast hk.le
  have hh := mul_le_mul_of_nonneg_left hc.vacant (sub_nonneg.mpr he)
  have ht : (k:ℝ)*H.u ≤ (k-(P.K:ℝ))*v := by linarith only [hh,hc.ratio_step]
  rw [show k-D=k-1-D+1 by omega,pow_succ]
  have h₁ := hc.nonneg
  have h₂ := H.blank.trans hc.vacant
  linarith only [mul_le_mul_of_nonneg_right ht
    (show 0 ≤ p*v^(k-1-D) by positivity)]

theorem Check.all (hc : H.Check a h p v D L) (hf : H.Box F.weight)
    (c : Chronology F S t e) (ha : |F.c| ≤ a) (hh : F.h ≤ h)
    (hb : MeanEnds F S e a) (hx : ∀ i ∈ S, v^2 ≤ 1-F.atHop i S^2) :
    H.cut F S ≤ F.weight S := by
  rcases le_total S.card D with hs|hs
  · exact hf.pays c hc.valid ha hh hs
  refine le_trans ?_ (SlopeFloor.weight hc.ranks c hh hb hs hx)
  refine hf.reduce (p:=fun k => p*v^(k-D)) (hc.at_least.trans hc.at_most) hs ?_ hc.next
  intro T ht he
  rw [Nat.sub_self,pow_zero,mul_one]
  refine le_trans ?_ hc.transfer
  rw [← he]
  refine hf.reduce hc.at_least (he.symm ▸ hc.at_most) (fun U hu hv => ?_)
    (H.ratio_step hc.at_least)
  rw [H.ratio_unit hc.at_least]
  refine (hf.pays (c.sub (hu.trans ht)) hc.valid ha hh (hv.trans_le hc.at_most)).trans ?_
  exact prod_le_one₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ =>
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg (F.atHop i U)]⟩

end Fund

end QXY.Polar
