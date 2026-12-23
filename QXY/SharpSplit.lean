module

public import QXY.Normal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform fractional displacement only needs a bound relative to the grid average. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough

variable {E : Type} [AddCommGroup E] [Module ℝ E] {w a W : E → ℝ} {t : E} {q b c : ℝ}

def EvenLine (w : E → ℝ) (t : E) (q : ℝ) :=
  ∀ (d : ℕ) [NeZero d] (x : E),
    |gridMean d (fun u => comb w t (x+u • t)) - comb w t x| ≤ q/2 * comb w t x

theorem bias_bounds {d : ℕ} [NeZero d] (he : EvenLine w t q) (hm : ∀ x, 0 < comb w t x) (x : E) :
    1-q/2 ≤ gridMean d (bias w t x) ∧ gridMean d (bias w t x) ≤ 1+q/2 := by
  have hv : gridMean d (bias w t x) =
      gridMean d (fun u => comb w t (x+u • t)) / comb w t x := by
    simp only [gridMean,bias,← sum_div]
    rw [div_right_comm]
  rw [hv,le_div_iff₀ (hm _),div_le_iff₀ (hm _)]
  have hh := abs_le.mp (he d x)
  constructor <;> linarith

section
variable (d : ℕ) [NeZero d] (h : LineLaw w t b) (ht : Period a t) (ha : Density w a)
  (hW : ∀ u : ℝ, Period W (u • t))

include h ht ha hW in
theorem allocation (hq : q ≤ 1) (he : EvenLine w t q) :
    ∃ c, 0 ≤ c ∧ c ≤ 1-q/2 ∧
      count w W (freed d t c a) 0 = (1-q)*count w W a 0 ∧
      count w W (excess d w t c a) 0 = q*count w W a 0 := by
  suffices ∃ c, 0 ≤ c ∧ c ≤ 1-q/2 ∧ count w W (freed d t c a) 0 = (1-q)*count w W a 0 by
    obtain ⟨c,h₁,h₂,h₃⟩ := this
    exact ⟨c,h₁,h₂,h₃,by linarith [total_count d h ht ha hW c 0]⟩
  have hb : 1-q ≤ (1-q/2)*(1-q/2) := by nlinarith [sq_nonneg q]
  have hz := count_nn h.pos ha W 0
  rcases hz.eq_or_lt with hz|hz
  · exact ⟨0,le_rfl,by linarith,by rw [free_count d h ht ha hW,← hz,zero_mul,mul_zero]⟩
  let v := gridMean d (bandMass w (slice W 0 a) t)
  have hw := hW 1
  rw [one_smul] at hw
  have hv : (1-q/2) * count w W a 0 ≤ v := by
    have hh := slice_density ha W 0
    refine hasSum_le (fun x => ?_) (hh.total.hasSum.mul_left (1-q/2))
      (fraction_mass d h (slice_per ht hw 0) hh)
    rw [mul_comm (1-q/2)]
    exact mul_le_mul_of_nonneg_left (bias_bounds (d:=d) he h.mass x).1
      (mul_nonneg (h.pos x).le (hh.nn x))
  have hp := lt_of_lt_of_le (mul_pos (show 0 < 1-q/2 by linarith) hz) hv
  refine ⟨(1-q)*count w W a 0 / v, div_nonneg
    (mul_nonneg (sub_nonneg.mpr hq) hz.le) hp.le, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right hb hz.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (by linarith)
  rw [free_count d h ht ha hW]
  exact div_mul_cancel₀ _ hp.ne'

include h ht ha in
theorem positive_left (he : EvenLine w t q) (hc : 0 ≤ c) (hc' : c ≤ 1-q/2) :
    Density w (excess d w t c a) := by
  refine ⟨fun x => mul_nonneg (ha.nn x) (sub_nonneg.mpr ?_), (excess_mass d h ht ha _).summable⟩
  have hp : 0 ≤ gridMean d (bias w t x) := grid_nonneg _ fun u _ _ =>
    h.rate.le.trans (h.bounds x u).1
  exact (mul_le_mul hc' (bias_bounds he h.mass x).2 hp (hc.trans hc')).trans
    (by nlinarith [sq_nonneg q])

end

theorem even_split {n : ℕ} {M : Ground n} {z : Chance} {v : Stream n}
    (hr : LocalRatio M.w) (ht : flux n v = 0)
    (h : LineLaw M.w v b) (he : EvenLine M.w v z.prob) : Split M v z := by
  intro d _ a ha hper
  have hw := neutral M ht
  obtain ⟨_,u,k,hc,hpass⟩ := allocation d h hper ha hw z.hi he
  exact ⟨_,_,free_density d h hper ha u,positive_left d h hper ha he u k,
    hc,hpass,total_score d h hper ha hw _,freed_period hper d _,
    fun s hs hst => excess_period d _ h (fun x => hr x s v hst) hs⟩

end QXY.Pulse
