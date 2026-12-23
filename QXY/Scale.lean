module

public import QXY.Interpolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A short even cylinder controlling an arbitrary large square.
Three spare widths allow both insertions to be handled at equal time. -/

@[expose] public section
noncomputable section

open Classical Filter Topology

namespace QXY

variable {m n l p : ℕ} {c b r J β : ℝ} {i : Bool}

theorem quarter_twice (hc : 0 ≤ c) (m n : ℕ) :
    1 - 4 * dropX m c n n ≤ boxZ m c (twice n) n 0 (Real.pi/2) / freeZ m c n n ^ 2 := by
  have h := ratio_dropY_linear hc m n n
  rw [dropY_swap m c n n,dropY,mul_sub,mul_one] at h
  have he : ratio m c n n * (boxZ m c (twice n) n 0 (Real.pi/2) / freeZ m c (twice n) n) =
      boxZ m c (twice n) n 0 (Real.pi/2) / freeZ m c n n ^ 2 := by
    rw [ratio,div_mul_div_comm,mul_comm (freeZ m c n n ^ 2),mul_div_mul_left _ _
      (freeZ_pos ..).ne']
  rw [he] at h
  nlinarith only [h,ratio_lower hc m n n, sq_nonneg (dropX m c n n)]

theorem thin_drop (hc : 0 ≤ c) (hn : Even (side n)) (hl : side n ≤ side l)
    (hl' : side l ≤ 8*side n) (m : ℕ) :
    dropX m c n l ≤ 64 * dropX m c n n := by
  obtain ⟨b,hb,he⟩ := free_root m n n c
  have h₁ := box_lower hc hn hl hl' hb he (Real.pi/2)
  have h₂ := box_upper hc hn hl hb he 0
  rw [dropX,boxZ_swap,freeZ_swap]
  have h₃ := div_le_div_of_nonneg_left (boxZ_pos m c l n 0 (Real.pi/2)).le
    (freeZ_pos m c l n) h₂
  linarith only [h₁,h₃,quarter_twice hc m n]

theorem long_free (hc : 0 ≤ c) (hn : Even (side n)) (hl : side n ≤ side l)
    (hl' : side l ≤ 8*side n) (hb : 0 < b) (he : freeZ m c n p = b^side n)
    (hd : dropX m c n p ≤ 1/64) : b^side l ≤ 2 * freeZ m c l p := by
  have h := box_lower hc hn hl hl' hb he 0
  change 16 * ratio m c n p - 15 ≤ freeZ m c l p / b ^ side l at h
  have ht : 1/2 ≤ freeZ m c l p / b ^ side l := by
    nlinarith only [hd,h,ratio_lower hc m n p,sq_nonneg (dropX m c n p)]
  linarith only [(le_div_iff₀ (pow_pos hb _)).mp ht]

structure Scale (m : ℕ) (c r : ℝ) (n l : ℕ) (b : ℝ) : Prop where
  even : Even (side n)
  size : 3 * side n ≤ side l
  pos : 0 < b
  root : freeZ m c n l = b^side n
  long : b^side l ≤ 2 * freeZ m c l l
  small : 4 * dropX m c n l < Real.exp (-r * side n)

theorem scales_exist (hJ : 0 < J) (hβ : 0 < β) (hr : 0 < r) (hm : r < mass m J β i) :
    ∀ᶠ l : ℕ in atTop, ∃ n b, Scale m (β*J) r n l b := by
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (good_scales hJ hβ hr hm (by norm_num : (0:ℝ) < 1/4096))
  filter_upwards [eventually_ge_atTop (3*k+12)] with l h
  obtain ⟨n,hn,he,he',hd⟩ := hk (side l/3-4) (by unfold side; omega)
  have hl : 3 * side n ≤ side l := by unfold side at *; omega
  have hl' : side l ≤ 8 * side n := by unfold side at *; omega
  have hl₀ : side n ≤ side l := by omega
  have hc := (mul_pos hβ hJ).le
  have hu := thin_drop hc hn hl₀ hl' m
  obtain ⟨b,hb,hb'⟩ := free_root m n l (β*J)
  have hp := Real.exp_pos (-r * side n)
  have hq := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (side_pos n).le)
  exact ⟨n,b,hn,hl,hb,hb',long_free hc hn hl₀ hl' hb hb' (by linarith only [hu,hd,hq]),
    by linarith only [hu,hd,hp]⟩

end QXY
