module

public import QXY.PatchGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two target sectors of a unit-current insertion with arbitrary divergence. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n : ℕ} {P v : Stream n} {h : Surface n} {B : ℝ}

structure Zone (n : ℕ) where
  P : Stream n
  whole : IntegerFlow P
  M : Medium n
  W : Stream n → ℝ
  rotates : ∀ f : Surface n, Period W (rot n f)
  adds : ∀ x, W (x+P) = W x + 1
  budget : ℝ

def reward (B : ℝ) := 2 * Real.exp (-softness*(2*B+8))

theorem reward_pos (B : ℝ) : 0 < reward B := by unfold reward; positivity

theorem shift_cost (M : Medium n) (he : Ray.energy v ≤ 2*B+8) (x : Stream n) :
    reward B * M.w x ≤ M.w (x+v) + M.w (x + -v) := by
  have hg : composed M.pot x ≤
      (1/2:ℝ)*composed M.pot (x+v) + (1/2:ℝ)*composed M.pot (x + -v) +
      softness * Ray.energy v := by
    simp only [composed,Ray.energy,mul_sum,← sum_add_distrib,Pi.add_apply,Pi.neg_apply]
    refine sum_le_sum fun e _ => ?_
    have h := soft_chord (M.soft e) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (x e + v e) (x e + -v e)
    rw [show (1-1/2:ℝ)*(x e + v e) + 1/2*(x e + -v e) = x e by ring] at h
    linarith
  have hu := mul_le_mul_of_nonneg_left he soft_pos.le
  have hc := convexOn_exp.2 (Set.mem_univ (composed M.pot (x+v)))
    (Set.mem_univ (composed M.pot (x + -v))) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hh := (Real.exp_le_exp.mpr (show -softness*(2*B+8) + composed M.pot x ≤
    (1/2:ℝ)*composed M.pot (x+v) + (1/2:ℝ)*composed M.pot (x + -v) by linarith)).trans hc
  rw [Real.exp_add] at hh
  unfold reward Medium.w boltz
  linarith

theorem shifted (Z : Zone n) {a : Stream n → ℝ} (ha : Density Z.M.w a)
    (ht : Period a (Z.P+rot n h)) (he : Ray.energy (Z.P+rot n h) ≤ 2*Z.budget+8) :
    reward Z.budget * count Z.M.w Z.W a 0 ≤ score Z.M.w Z.W a := by
  let t := Z.P + rot n h
  have hW : ∀ x, Z.W (x+t) = Z.W x + 1 := by
    intro x
    rw [show x+t = x+Z.P+rot n h by unfold t; abel,Z.rotates h _ ,Z.adds]
  have ht' : Period a (-t) := fun x => by rw [← ht (x + -t),show x + -t + (Z.P+rot n h) = x by unfold t; abel]
  have hW' : ∀ x, Z.W (x + -t) = Z.W x + -1 := fun x => by
    simpa only [neg_add_cancel_right,← sub_eq_add_neg,sub_add_cancel] using
      eq_sub_of_add_eq (hW (x-t)).symm
  refine hasSum_le (fun x => ?_) ((slice_density ha Z.W 0).total.hasSum.mul_left _)
    ((moved_count ha ht hW).add (moved_count ha ht' hW'))
  simpa only [mul_assoc,add_mul] using mul_le_mul_of_nonneg_right
    (shift_cost Z.M he x) ((slice_density ha Z.W 0).nn x)

def lattice (d : ℕ) (f : Surface n) := Grid d (lift f)
def snap (n : ℕ) (f : Surface n) (x : Site n) :=
  (⌊(side n:ℝ)*f x⌋:ℝ)/(side n:ℝ)

theorem snap_grid (f : Surface n) : lattice (side n) (snap n f) :=
  fun x => ⟨⌊(side n:ℝ)*f (project n x)⌋,rfl⟩

theorem snap_gap (f : Surface n) (x : Site n) :
    0 ≤ f x - snap n f x ∧ f x - snap n f x ≤ 1/(side n:ℝ) := by
  have ht : 0 < (side n:ℝ) := by unfold side; positivity
  rw [snap,sub_nonneg,div_le_iff₀ ht,sub_le_iff_le_add,← add_div,le_div_iff₀ ht]
  constructor <;> linarith [Int.floor_le ((side n:ℝ)*f x),
    Int.lt_floor_add_one ((side n:ℝ)*f x)]

theorem snap_keeps (hp : IntegerFlow P) (f : Surface n) {e : Bond n}
    (hh : (P+rot n f) e = 0) : (P+rot n (snap n f)) e = 0 := by
  obtain ⟨k,hk⟩ := hp e
  rw [Pi.add_apply,hk,rot_at] at hh ⊢
  have he : (side n:ℝ)*f (head e) = (side n:ℝ)*f (tail e) + ((side n:ℤ)*k:ℤ) := by
    rw [Int.cast_mul,Int.cast_natCast]
    linarith [congrArg ((side n:ℝ)*·) hh]
  have ht : 0 < (side n:ℝ) := by unfold side; positivity
  rw [snap,snap,he,Int.floor_add_intCast]
  push_cast
  field_simp
  ring

theorem snap_energy (P : Stream n) (f : Surface n) :
    Ray.energy (P+rot n (snap n f)) ≤ 2*Ray.energy (P+rot n f) + 8 := by
  have ht : 0 < (side n:ℝ) := by unfold side; positivity
  have he : (∑ _ : Bond n, 4*(1/(side n:ℝ))^2) = 8 := by
    rw [sum_const,card_univ,nsmul_eq_mul,card_bond]
    push_cast
    field_simp
    norm_num
  rw [← he,Ray.energy,Ray.energy,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  let a := (P+rot n f) e
  let b := (P+rot n (snap n f)) e
  have hu : |b-a| ≤ 1/(side n:ℝ) := by
    simp only [a,b,Pi.add_apply,rot_at,abs_le]
    constructor <;> linarith [(snap_gap f (tail e)).1,(snap_gap f (tail e)).2,
      (snap_gap f (head e)).1,(snap_gap f (head e)).2]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hh
  change b^2 ≤ 2*a^2+_
  nlinarith [sq_nonneg (b-2*a)]

end QXY.Dipole
