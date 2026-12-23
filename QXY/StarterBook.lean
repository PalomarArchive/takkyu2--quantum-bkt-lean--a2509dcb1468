module

public import QXY.TailStage
public import QXY.MeterShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite certificates before the stable scale. Logarithms are bounded by rational comparisons. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {R b : ℕ} {i j : Label n}
variable {M : Ground n} {U V : Device} {E K : ℝ} {t : Chance} {P : Finset (Site n) → ℝ}
variable {G : Rules}
variable {a u a' u' w g E' K' : ℝ} {H : ℕ} {C : Ground n → Prop}
variable {Z q L : ℝ} {p : ℕ} {v : ℕ → ℝ} {l : ℕ}

def extraLog (j p : ℕ) : ℝ := (j:ℝ)*(69314/100000) + 32*p/(2000000+p:ℝ)

theorem extra_bound (hr : 1 ≤ r) (j p : ℕ)
    (hc : (2:ℝ)^j*((1000000+p)/1000000:ℝ)^16 * r ≤ h) :
    extraLog j p ≤ Real.log ((h:ℝ)/r) := by
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  refine le_trans ?_ (Real.log_le_log (by positivity) ((le_div_iff₀ hp).mpr hc))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,extraLog]
  push_cast
  apply add_le_add (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity))
  have ht := Polar.log_gap (Nat.cast_nonneg (α:=ℝ) p)
    (show (p:ℝ)<2000000+p by linarith)
  rw [add_sub_cancel_right,show (2000000:ℝ)+p+p=2*(1000000+p) by ring,
    ← Real.log_div (by positivity) (by norm_num),
    show 2*(1000000+(p:ℝ))/2000000 = (1000000+p)/1000000 by ring] at ht
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

def firstChance : Chance := ⟨1/700,by norm_num,by norm_num⟩

def paceBound (r : ℕ) : ℝ := if r = 5 then 303/1000 else 13/5/(r:ℝ)

theorem pace_smooth (hr : 1 ≤ r) (h : ℕ) :
    Smooth r h (wedge r h) (paceBound r) := by
  rw [paceBound]
  split
  next he => subst r; exact five_smooth _
  exact wedge_smooth hr _

structure Stage where
  r : ℕ
  D : ℕ
  E : ℝ
  K : ℝ
  a : ℝ
  u : ℝ

def Stage.Ok (n : ℕ) (s : Stage) :=
  ∀ (C : Ground n → Prop) g, Terms C g 89 firstChance → Funds C g 0 s.r s.D s.E s.K s.a s.u

theorem last_stage (s : Stage) (hv : Late s.r s.D s.E s.K s.a s.u 12) : s.Ok n :=
  fun _ _ ht => tail_funds ht hv

theorem from_next (s t : Stage) (h d b k j p : ℕ) (w : ℝ)
    (ht : Timing d 0 h s.r b s.D t.r) (hc : Cap s.r h w)
    (hd : s.D+2*h-1 ≤ t.D)
    (he : s.E*w^2 ≤ t.E) (hl : s.K*(1+2*w) ≤ t.K)
    (hb : s.E ≤ 9) (ha : 0 ≤ s.a) (hu : 0 ≤ s.u)
    (hj : (d:ℝ)^2*(s.a+s.u) ≤ 1/2) (ha' : 0 ≤ t.a) (hu' : 0 ≤ t.u)
    (h₁ : normalCost d s.a s.u (Rough.ticket k) ≤ t.a) (h₂ : largeCost d s.a s.u ≤ t.u)
    (hk : 10 ≤ k) (hv : (2:ℝ)^j*((1000000+p)/1000000:ℝ)^16 * s.r ≤ h)
    (h₃ : s.E*8*((k:ℝ)+3) ≤ 89*(24/19*extraLog j p-gapFee s.r))
    (h₄ : 9*s.K*paceBound s.r*((k:ℝ)+3) ≤ 89*(24/19*extraLog j p-gapFee s.r))
    (hn : t.Ok n) : s.Ok n := by
  intro C g hP
  refine funds_choice hP.target hP.upper hP.final hb ha hu ht hc hd he hl hj ha' hu' h₁ h₂ ?_
    (fun _ => hn C g hP)
  intro hN M hM U hU
  have hh := ht.margin
  exact hP.lane (by omega) hc.inner hc.outer hk hM hU (pace_smooth hc.inner h)
    (extra_bound hc.inner _ _ hv) h₃ h₄

def stepZero : Stage :=
  ⟨5,6,133650/100000,3313/1000,30376429/10^14,24638176/10^16⟩

def startingRate : ℝ := 46/1000000

theorem initial_stage (hP : Terms C g 89 firstChance) (hQ : stepZero.Ok n) :
    Funds C g 1 1 1 1 1 startingRate 0 := by
  refine funds_choice (d:=7) (h:=3) (b:=3) (w:=115607/100000) (t:=firstChance)
    hP.target hP.upper hP.final (by norm_num) (by norm_num [startingRate]) le_rfl
    ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ ⟨?_,?_,?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun hn M hm U hc => hP.initial (by omega) hm hc) (fun _ => hQ C g hP)
  all_goals norm_num [startingRate,stepZero,firstChance,volume,normalCost,largeCost,onset,reserve]

end QXY.Cluster
