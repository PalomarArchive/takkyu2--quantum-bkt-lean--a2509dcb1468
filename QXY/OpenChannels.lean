module

public import QXY.Channels
public import QXY.SourcePath
public import QXY.UnitFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Allowed integral translations, and a winding estimate for either direction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n : ℕ} {P : Stream n} {C : Channels n} {X : Finset (Site n)}
  {Z : Zone n} {a : Stream n → ℝ} {k : ℤ} {f : Surface n}

theorem via_integer (hp : IntegerFlow P) (hf : ∀ x, ∃ l : ℤ, f x = (l:ℝ)) :
    IntegerFlow (via P k f) := by
  intro e
  obtain ⟨p,hp⟩ := hp e
  obtain ⟨b,hb⟩ := hf (tail e)
  obtain ⟨c,hc⟩ := hf (head e)
  exact ⟨k*p+(b-c),by simp [via,rot_at,hp,hb,hc]⟩

theorem via_source (P : Stream n) (k : ℤ) (f : Surface n) (y : Site n) :
    source y (via P k f) = k * source y P := by
  rw [via,map_add,map_smul,rot_source,smul_eq_mul,add_zero]

theorem via_blocked {u : Stream n} (v : Stream n) (h : ∀ c ∈ X, Blank u c 2) :
    Blocked X (v+u) ↔ Blocked X v := by
  refine forall_congr' fun e => forall_congr' fun he => ?_
  obtain ⟨c,hc,hd⟩ : ∃ c ∈ X, dist c e.1 ≤ 1 := by
    by_cases hu : e.1 ∈ X
    · exact ⟨e.1,hu,by simp⟩
    exact ⟨tip e,of_not_not (fun hv => he ⟨hu,hv⟩),dist_tip e⟩
  rw [Pi.add_apply,h c hc _ (inner_of_touch hd),add_zero]

def ringZone (C : Channels n) (i : Bool) (b : ℝ) : Zone n where
  P := loop n i
  whole := loop_integer n i
  M := corridor C b
  W := fun v => periodSum n i v + b
  rotates f v := by simp only [periodSum_add,periodSum_rot,add_zero]
  adds v := by simp only [periodSum_add,loop_unit]; ring
  budget := 8

theorem ring_free (D : Site n → ℝ) (i : Bool) (X : Finset (Site n)) :
    Free (loop n i) X (condition X D) := by
  intro k f hf h v
  have he : Charges D (v+via (loop n i) k f) ↔ Charges D v := by
    simp only [Charges,map_add,via_source,loop_closed,mul_zero,add_zero]
  rw [condition,condition,integers_add (via_integer (loop_integer n i) hf),he,via_blocked _ h]

theorem pay (T : Trial Z.P Z.budget) (ha : Density Z.M.w a) (hx : Free Z.P X a) :
    prize T X * reward Z.budget * count Z.M.w Z.W a 0 ≤ score Z.M.w Z.W a :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (prize_le T X)
    (reward_pos _).le) (count_nn Z.M.pos ha Z.W 0)).trans
      (release T (level_ok n) ha hx)

theorem pay_event (T : Trial Z.P Z.budget) (ha : Density Z.M.w a) (hx : Free Z.P X a) :
    prize T X * reward Z.budget * massOf Z.M.w a ≤
      3 * ∑' v, Z.M.w v * a v * bit (Z.W v ≠ 0) := by
  have hs := pay T ha hx
  have ht := count_total Z.M.pos ha Z.W
  have h₁ := score_nn Z.M.pos ha Z.W
  have hr : reward Z.budget ≤ 2 := by
    have := T.pos
    exact mul_le_of_le_one_right (by norm_num)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr soft_pos.le)
        (by positivity)))
  have he : prize T X * reward Z.budget ≤ 2 := (mul_le_of_le_one_left
    (reward_pos _).le ((prize_le T X).trans (gain_range ..).2)).trans hr
  have h₂ := mul_le_mul_of_nonneg_right he
    (show 0 ≤ massOf Z.M.w a - count Z.M.w Z.W a 0 by linarith)
  refine le_trans (b:=3*(massOf Z.M.w a - count Z.M.w Z.W a 0)) (by linarith) ?_
  refine le_of_eq (congrArg (fun z : ℝ => 3*z) ?_)
  rw [count,massOf,massOf,← ha.total.tsum_sub (slice_density ha Z.W 0).total]
  exact tsum_congr fun v => by by_cases h : Z.W v = 0 <;> simp [h,slice,bit]

theorem channel_loop (C : Channels n) (i : Bool) (b : ℝ) (D : Site n → ℝ) :
    prize (around n i) C.B * reward 8 * (∑' z, transport C D z) ≤
      3 * ∑' z, transport C D z * bit (periodSum n i (realFlow z) + b ≠ 0) := by
  let M := corridor C b
  let a := condition C.B D
  let W := fun v => periodSum n i v + b
  have ht := pay_event (Z:=ringZone C i b) (around n i)
    (corridor_density C b D) (ring_free D i C.B)
  have h₁ := condition_support C.B D M.w
  have h₂ : Function.support (fun v => M.w v * a v * bit (W v ≠ 0)) ⊆ Set.range realFlow := by
    intro v hv
    exact h₁ (fun he => hv (by change M.w v * a v * _ = 0; exact mul_eq_zero_of_left he _))
  change prize (around n i) C.B * reward 8 * massOf M.w a ≤
    3 * ∑' v, M.w v * a v * bit (W v ≠ 0) at ht
  rw [massOf,← realFlow_inj.tsum_eq h₁,← realFlow_inj.tsum_eq h₂] at ht
  simpa only [M,a,W,corridor_eq] using ht

end QXY.Dipole
