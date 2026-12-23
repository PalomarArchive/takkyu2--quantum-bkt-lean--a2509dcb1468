module

public import QXY.Multiscale
public import QXY.GreenSpan
public import QXY.SlopeFive
public import QXY.Target
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An interface between explicit tests and the winding replacement inequality. -/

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
variable {Z q L : ℝ} {v : ℕ → ℝ} {l : ℕ}

def Priced (M : Ground n) (q : ℝ) (t : Chance) :=
  ∀ f, flux n f = 0 → energy f ≤ q → (∀ e, |f e| ≤ q/9) → Split M f t

def allowance (Z : ℝ) (k : ℕ) := Z / ((k:ℝ)+3)

structure Terms (C : Ground n → Prop) (g Z : ℝ) (t : Chance) : Prop where
  target : 0 ≤ g
  upper : g ≤ 1
  rate : 85 ≤ Z
  final : ∀ M, C M → Ends M g
  first : ∀ M, C M → Priced M (120/17) t
  later : ∀ k, 10 ≤ k → ∀ M, C M → Priced M (allowance Z k) (ticket k)

theorem book_square (hn : 2*h < side n) (hp : Profile r h v) (ha : Adequate r h v)
    (hs : Smooth r h v L) (hc : Control n D E K U)
    (he : E*8 ≤ q*spanSum r h v) (hl : 9*K*L ≤ q*spanSum r h v) (ht : Priced M q t) :
    Available M U r h t := by
  intro x
  have hf := hs.sketch hp
  have hg := hf.probe hn x
  have hu := hg.legal
  refine ⟨_,hg,ht _ ?_ ?_ ?_⟩
  · rw [flux_curl (hc.rise hu hg.loop),Int.cast_zero]
  · refine (hc.cost hu).trans ?_
    rw [hf.energy hn x]
    refine (mul_le_mul_of_nonneg_left (hp.normal ha) hc.ene).trans ?_
    rwa [← mul_div_assoc,div_le_iff₀ hp.pos]
  intro e
  have hx := hc.slope hu hf.positive (hf.lipschitz hn _)
  rw [curl_at]
  refine (near_cost hx (mul_nonneg hc.lip hf.positive) (dual_ends e).1).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hp.pos]
  linarith only [hl]

theorem Terms.initial (ht : Terms C g Z t) (hn : 2*3 < side n)
    (hM : C M) (hc : Control n D 1 1 U) :
    Available M U 1 3 t := by
  refine book_square hn bow_profile bow_ok bow_smooth hc ?_ ?_ (ht.first M hM) <;>
    rw [bow_span] <;> norm_num

theorem Terms.lane (ht : Terms C g Z t) (hn : 2*h < side n) (hr : 1 ≤ r) (hh : r < h)
    (hk : 10 ≤ k) (hM : C M) (hc : Control n D E K U) (hs : Smooth r h (wedge r h) L)
    (hu : q ≤ Real.log ((h:ℝ)/r))
    (he : E*8*((k:ℝ)+3) ≤ Z*(24/19*q-gapFee r))
    (hl : 9*K*L*((k:ℝ)+3) ≤ Z*(24/19*q-gapFee r)) :
    Available M U r h (ticket k) := by
  have hz : 0 ≤ Z := by linarith [ht.rate]
  have hp := (sub_le_sub_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 24/19))
    (gapFee r)).trans (wedge_span hr hh)
  refine book_square hn (wedge_profile hr hh) (wedge_ok hr hh) hs hc ?_ ?_ (ht.later _ hk M hM)
  all_goals
    rw [allowance,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact le_trans (by assumption) (mul_le_mul_of_nonneg_left hp hz)

end QXY.Cluster
