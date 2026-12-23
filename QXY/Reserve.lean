module

public import QXY.DiskCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The energy reserve in the release tree. The initial field may carry two opposite sources. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n j : ℕ} {P : Stream n} {B : ℝ} {x : Site n} {Z : Zone n}
  {K : Mask n} {X A : Finset (Site n)} {w : Site n → ℝ} {h : Surface n}

structure Trial (P : Stream n) (B : ℝ) where
  start : Surface n
  point : Site n
  support : ∀ x, x ≠ 0 → x ≠ point → source x P = 0
  pos : 0 < B
  low : Ray.energy (P + rot n start) / B ≤ 1/8

def Trial.v (T : Trial P B) := P + rot n T.start

def Trial.weight (T : Trial P B) (x : Site n) :=
  (∑ i : Bool, T.v (x,i)^2) + bit (x = 0) * B + bit (x = T.point) * B

theorem Trial.w_nn (T : Trial P B) (x : Site n) : 0 ≤ T.weight x :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (bit_nn _) T.pos.le))
    (mul_nonneg (bit_nn _) T.pos.le)

theorem Trial.w_le (T : Trial P B) (b : Bond n) : T.v b ^ 2 ≤ T.weight b.1 := by
  rcases b with ⟨x,i⟩
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (single_le_sum (f:=fun i => T.v (x,i)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
    (mul_nonneg (bit_nn _) T.pos.le)) (mul_nonneg (bit_nn _) T.pos.le)

theorem Trial.no_source (T : Trial P B) (hx : T.weight x < B) : source x P = 0 := by
  have hn : 0 ≤ ∑ i : Bool, T.v (x,i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := mul_nonneg (bit_nn (x = 0)) T.pos.le
  have h₂ := mul_nonneg (bit_nn (x = T.point)) T.pos.le
  unfold Trial.weight at hx
  refine T.support _ (fun e => ?_) (fun e => ?_) <;> rw [bit_true e] at hx <;> linarith

theorem Trial.mass (T : Trial P B) : ∑ x, T.weight x ≤ 3 * B := by
  have he : Ray.energy T.v ≤ (1/8:ℝ)*B := (div_le_iff₀ T.pos).mp T.low
  rw [Ray.energy,Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool,sum_add_distrib] at he
  simp [Trial.weight,sum_add_distrib,bit]
  linarith [T.pos]

def reserve (w : Site n → ℝ) (B : ℝ) : ℕ → ℕ → Finset (Site n) → ℝ
  | 0, _, X => bit (X = ∅)
  | k+1, j, X => nextMask j X (reserve w B k (j+1)) - charge w j X / B

theorem reserve_le (hw : ∀ c, 0 ≤ w c) (hb : 0 < B) (k j : ℕ) (X : Finset (Site n)) :
    reserve w B k j X ≤ 1 := by
  induction k generalizing j X with
  | zero => rw [reserve]; exact bit_le _
  | succ k ih =>
    rw [reserve]
    exact (sub_le_self _ (div_nonneg (charge_nn hw _ _) hb.le)).trans
      (((nextMask j X).mono (g:=fun _ => 1) (fun Y => ih (j+1) Y)).trans_eq
        ((nextMask j X).const 1))

theorem energy_nn (v : Stream n) : 0 ≤ Ray.energy v := sum_nonneg fun _ _ => sq_nonneg _

theorem finale (Z : Zone n) (hk : Closed K (Z.P+rot n h))
    (he : Ray.energy (Z.P+rot n h) ≤ Z.budget) (j : ℕ) :
    Succeed Z (Box Z.P K j ∅) 1 := by
  refine ⟨side n,by unfold side; omega,fun a ha hr => ?_⟩
  have ht := hr 1 _ (snap_grid h) (by
    refine ⟨?_,by simp [pegs]⟩
    rw [via_one]
    exact fun e h₁ => snap_keeps Z.whole _ (hk e h₁))
  rw [via_one] at ht
  rw [one_mul]
  exact shifted Z ha ht ((snap_energy _ _).trans (by linarith))

theorem Trial.solenoidal (T : Trial P B) (h : Surface n) (hx : charge T.weight j X < B)
    (ha : A ⊆ X) (c : Site n) (hc : c ∈ A) : Solenoidal (P + rot n h) c (24*radius j) := by
  intro y hy
  have he := T.no_source (lt_of_le_of_lt (charge_ge T.w_nn (ha hc) hy) hx)
  rw [map_add,rot_source,he,zero_add]

end QXY.Dipole
