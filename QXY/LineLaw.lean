module

public import QXY.PhaseBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Changing the fractional offset in one lattice direction, preserving each sector. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {E : Type} [AddCommGroup E] [Module ℝ E] {w a : E → ℝ} {t : E} {b : ℝ}

def comb (w : E → ℝ) (t x : E) := ∑' k : ℤ, w (x+k • t)

def bias (w : E → ℝ) (t x : E) (u : ℝ) := comb w t (x+u • t) / comb w t x

structure LineLaw (w : E → ℝ) (t : E) (b : ℝ) : Prop where
  pos : ∀ x, 0 < w x
  rate : 0 < b
  mass : ∀ x, 0 < comb w t x
  near : ∀ x (u : ℝ), b * comb w t x ≤ comb w t (x + u • t)

omit [Module ℝ E] in
theorem comb_period (w : E → ℝ) (t x : E) (j : ℤ) :
    comb w t (x+j • t) = comb w t x := by
  unfold comb
  rw [← (Equiv.addLeft j).tsum_eq (fun k : ℤ => w (x+k • t))]
  exact tsum_congr fun k => by simp only [Equiv.coe_addLeft,add_smul,add_assoc]

variable (h : LineLaw w t b)

include h in
theorem LineLaw.sum (x : E) : HasSum (fun k : ℤ => w (x+k • t)) (comb w t x) :=
  by
    suffices hs : Summable (fun k : ℤ => w (x+k • t)) from hs.hasSum
    exact by_contra fun he => (h.mass x).ne' (tsum_eq_zero_of_not_summable he)

include h in
theorem LineLaw.bounds (x : E) (u : ℝ) : b ≤ bias w t x u ∧ bias w t x u ≤ b⁻¹ := by
  refine ⟨(le_div_iff₀ (h.mass x)).mpr (h.near _ _),?_⟩
  have ha := h.near (x+u • t) (-u)
  rw [neg_smul,add_neg_cancel_right] at ha
  rw [bias,div_le_iff₀ (h.mass x),le_inv_mul_iff₀ h.rate]
  exact ha

include h in
theorem bias_sum (ht : Period a t) (ha : Density w a) (u : ℝ) :
    HasSum (fun x => w x * a x * bias w t x u) (bandMass w a t u) ∧
    Summable (along w a t u) := by
  let f (x : E) (k : ℤ) := w x * a x / comb w t x * w (x + u • t + k • t)
  let g (x : E) (k : ℤ) := w (x + (-k) • t) * a x / comb w t x * w (x + u • t)
  have hf (x : E) : HasSum (f x) (w x * a x * bias w t x u) := by
    rw [bias,← mul_div_assoc,← div_mul_eq_mul_div]
    exact (h.sum (x + u • t)).mul_left _
  have hg (x : E) : HasSum (g x) (along w a t u x) := by
    have hh := ((((Equiv.neg ℤ).hasSum_iff.mpr (h.sum x)).mul_right (a x)).div_const
      (comb w t x)).mul_right (w (x + u • t))
    rw [mul_div_cancel_left₀ _ (h.mass x).ne',mul_comm] at hh
    exact hh
  have hn : 0 ≤ Function.uncurry f := fun ⟨x,k⟩ => mul_nonneg
    (div_nonneg (mul_nonneg (h.pos _).le (ha.nn _)) (h.mass _).le) (h.pos _).le
  have hfs : Summable (Function.uncurry f) := by
    rw [summable_prod_of_nonneg hn]
    refine ⟨fun x => (hf x).summable,?_⟩
    simp only [Function.uncurry_apply_pair,(hf _).tsum_eq]
    exact Summable.of_nonneg_of_le (fun x => mul_nonneg (mul_nonneg (h.pos x).le (ha.nn x))
      (h.rate.le.trans (h.bounds x u).1)) (fun x => mul_le_mul_of_nonneg_left
        (h.bounds x u).2 (mul_nonneg (h.pos x).le (ha.nn x))) (ha.total.mul_right b⁻¹)
  have he (x : E) (k : ℤ) : g x k = f (x+(-k) • t) k := by
    have hp : Function.Periodic a t := ht
    unfold f g
    rw [comb_period,hp.zsmul (-k) x,
      show x+(-k) • t+u • t+k • t = x+u • t by rw [neg_smul]; abel]
  let e : E × ℤ ≃ E × ℤ := {
    toFun := fun p => (p.1+(-p.2) • t,p.2)
    invFun := fun p => (p.1+p.2 • t,p.2)
    left_inv := by rintro ⟨x,k⟩; simp
    right_inv := by rintro ⟨x,k⟩; simp }
  have ht' : Summable (Function.uncurry g) :=
    (e.summable_iff.mpr hfs).congr (by intro ⟨x,k⟩; exact (he x k).symm)
  have heq : (∑' x, ∑' k, f x k) = ∑' x, ∑' k, g x k := by
    rw [← hfs.tsum_comm,← ht'.tsum_comm]
    refine tsum_congr fun k => ?_
    rw [← (Equiv.addRight ((-k) • t)).tsum_eq (fun x => f x k)]
    exact tsum_congr fun x => (he x k).symm
  have hab := ht'.tsum_prod.symm
  have ham := hfs.tsum_prod
  have ht'' : HasSum (along w a t u) (∑' p, Function.uncurry g p) :=
    ht'.hasSum.prod_fiberwise hg
  refine ⟨?_,ht''.summable⟩
  rw [bandMass,ht''.tsum_eq,← ham.trans (heq.trans hab)]
  exact hfs.hasSum.prod_fiberwise hf

end QXY.Rough
