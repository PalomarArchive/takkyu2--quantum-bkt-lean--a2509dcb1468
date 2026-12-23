module

public import QXY.TailQuote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One transition of the stable large-scale estimate. -/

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

def jump (p r : ℕ) := (p+2)*r
def reach (p r : ℕ) := 2*((p+1)*r)

theorem jump_square (hp : 4096 ≤ p) (r : ℕ) :
    (jump p r:ℝ)^2 ≤ 2*(p:ℝ)^2*(r:ℝ)^2 := by
  have hh : (4096:ℝ) ≤ p := by exact_mod_cast hp
  unfold jump
  push_cast
  rw [mul_pow]
  gcongr
  nlinarith

theorem reach_area (hp : 4096 ≤ p) (hr : 5 ≤ r) :
    (volume (reach p r):ℝ) ≤ areaRate p r ∧ (reach p r:ℝ)^2 ≤ areaRate p r := by
  have hh : (4096:ℝ) ≤ p := by exact_mod_cast hp
  have ht : (5:ℝ) ≤ r := by exact_mod_cast hr
  have h : 2*(reach p r:ℝ)+1 ≤ 5*(p:ℝ)*r := by
    unfold reach
    push_cast
    nlinarith
  rw [volume,areaRate]
  push_cast
  rw [show 25*(p:ℝ)^2*r^2 = (5*p*r:ℝ)^2 by ring]
  constructor
  · exact pow_le_pow_left₀ (by positivity) h _
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (reach p r)]) _

def Late (r D : ℕ) (E K a u : ℝ) (l : ℕ) : Prop :=
  5 ≤ r ∧ 0 < D ∧ D ≤ 2*r ∧ 12 ≤ l ∧ E ≤ ceiling ↑(2^l:ℕ) ∧ K ≤ (r:ℝ)/2 ∧
    0 ≤ a ∧ 0 ≤ u ∧ a ≤ regularRate ↑(2^l:ℕ) r ∧ u ≤ largeRate ↑(2^l:ℕ) r

theorem late_stage (ht : Terms C g Z t) (hs : Late r D E K a u l)
    (hnext : reach (2^l) r < side n → ∀ R H E' K' a' u', r < R →
      Late R H E' K' a' u' (l+1) → Funds C g 0 R H E' K' a' u') :
    Funds C g 0 r D E K a u := by
  obtain ⟨hr,hd,hD,hl,he,hk,ha,hu,ha',hu'⟩ := hs
  let p := 2^l
  let R := jump p r
  have hp : 4096 ≤ p := width_lower hl
  have hh : (4096:ℝ) ≤ p := by exact_mod_cast hp
  have hps : (0:ℝ)<p := by linarith
  have hrs : (0:ℝ)<r := Nat.cast_pos.mpr (by omega)
  have hv := reach_area hp hr
  have hj := jump_square hp r
  have hi : r < R := lt_mul_of_one_lt_left (by omega) (by omega)
  have hR : (0:ℝ)<R := Nat.cast_pos.mpr (by omega)
  have hE : E ≤ 9 := he.trans ((sub_le_self _ (by positivity)).trans (by norm_num))
  refine funds_choice (t:=Rough.ticket (2*l+7)) ht.target ht.upper ht.final hE ha hu
    (late_timing hp hd hD) (late_cap hr hp) (H:=2*R) ?_ (late_energy hp he) (late_slope hp hk)
    (small_finish hh hrs hv.2 ha hu ha' hu') ?_ ?_
    (normal_rate hps hrs hv.1 (by positivity) (tail_ticket l) ha hu ha' hu' hR hj)
    (large_rate hps hrs hv.1 (by positivity) ha hu ha' hu' hR hj) ?_ ?_
  · unfold R jump
    simp only [add_mul,two_mul]
    omega
  · unfold regularRate; positivity
  · unfold largeRate; positivity
  · intro hn M hM U hc
    refine ht.late hr hl he hk ?_ hM hc
    change 2*(p*r) < side n
    rw [Nat.sub_zero,Nat.add_mul,Nat.one_mul] at hn
    omega
  intro hn
  refine hnext hn _ _ _ _ _ _ hi ?_
  rw [Late,pow_succ',Nat.cast_mul (α:=ℝ) 2 (2^l),Nat.cast_ofNat]
  exact ⟨hr.trans hi.le,by omega,le_rfl,by omega,by push_cast; exact le_rfl,le_rfl,
    by unfold regularRate; positivity,by unfold largeRate; positivity,le_rfl,le_rfl⟩

theorem tail_funds (ht : Terms C g Z t) (hs : Late r D E K a u l) :
    Funds C g 0 r D E K a u := by
  suffices ∀ i : ℕ, side n ≤ r+i → Funds C g 0 r D E K a u from this (side n) (by omega)
  intro i hi
  induction i generalizing r D E K a u l with
  | zero =>
    refine late_stage ht hs ?_
    intro hn
    unfold reach at hn
    rw [add_mul,one_mul] at hn
    omega
  | succ i ih =>
    refine late_stage ht hs ?_
    intro _ R H E' K' a' u' hh hv
    exact ih hv (by omega)

end QXY.Cluster
