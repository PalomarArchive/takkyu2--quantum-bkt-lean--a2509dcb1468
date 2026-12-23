module

public import QXY.Shots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All normalized letters split into local actions, including the positive diagonal shift. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix QXY.Ray

variable {m n ν : ℕ} {u : Site n → ℝ}

theorem rise_here (ν : ℕ) (x y : Site n) (r : Digit m) (g : ℝ → ℝ) :
    ∑ b : Digit m, here y (matrixUnit m ν) x r b * g b.val =
      (if x = y then lam m ν r.val else 1) * g ((r.val:ℝ) - bit (x = y)) := by
  by_cases h : x = y
  · simpa [here,h,bit] using rise_action ν r g
  simp [here,h,bit,Matrix.one_apply]

theorem fall_here (ν : ℕ) (x y : Site n) (r : Digit m) (g : ℝ → ℝ) :
    ∑ b : Digit m, here y (matrixUnit m ν)ᵀ x r b * g b.val =
      (if x = y then lam m ν ((r.val:ℝ)+1) else 1) * g ((r.val:ℝ) + bit (x = y)) := by
  by_cases h : x = y
  · simpa [here,h,bit] using fall_action ν r g
  simp [here,h,bit,Matrix.one_apply]

theorem end_action (ν : ℕ) (x : Site n) (q : Shot n) (r : Digit m) (g : ℝ → ℝ) :
    ∑ b : Digit m, endUnit m ν x q r b * g b.val =
      tipFactor m ν x q r.val * g ((r.val:ℝ) + kick x q) := by
  rcases q with _|⟨y,z⟩
  · simp [endUnit,tipFactor,kick,Matrix.one_apply]
  simp only [endUnit,Matrix.mul_apply,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,fall_here]
  rw [rise_here ν x y r (fun v => (if x = z then lam m ν (v+1) else 1) * g (v+bit (x=z))),
    tipFactor,kick,mul_assoc]
  rw [sub_add_eq_add_sub,show (r.val:ℝ)-bit (x=y)+bit (x=z) =
    r.val+(bit (x=z)-bit (x=y)) by ring]

def diagRate (m ν : ℕ) (a v : ℝ) :=
  (ν:ℝ)⁻¹ * max 0 (room m ν - a * (v-ν)^2)

theorem diag_nn (m ν : ℕ) (a v : ℝ) : 0 ≤ diagRate m ν a v :=
  mul_nonneg (by positivity) (le_max_left ..)

theorem diag_eq {a : ℝ} (ha : a ≤ 1) (r : Digit m) :
    diagRate m ν a r.val = (ν:ℝ)⁻¹ * (room m ν - a * ((r.val:ℝ)-ν)^2) := by
  rw [diagRate,max_eq_right (sub_nonneg.mpr
    ((mul_le_of_le_one_left (sq_nonneg _) ha).trans ((high_self m ν).bounds r)))]

def onSite (m ν : ℕ) (u : Site n → ℝ) (x : Site n) : Glyph n → LocalOp m
  | .inl a => endUnit m ν x (some (dst a,src a))
  | .inr y => here y (diagonal fun r : Digit m => diagRate m ν (u y) r.val) x

theorem scaled_tensor (hu : Slots u) (m ν : ℕ) (a : Glyph n) :
    (ν:ℝ)⁻¹ • letter m ν (room m ν) u a = tensor (fun x => onSite m ν u x a) := by
  rcases a with a|y
  · exact endOp_tensor m ν (some (dst a,src a))
  rw [stay_eq]
  ext σ τ
  simp only [onSite,Matrix.smul_apply,smul_eq_mul,tensor_here,diagonal_apply,diag_eq (hu y)]
  by_cases h : σ = τ
  · simp [h]
  have k : σ y = τ y → ¬∀ x, x ≠ y → σ x = τ x := by
    intro he hg
    apply h
    funext x
    by_cases e : x = y
    · exact e.symm ▸ he
    exact hg _ e
  by_cases he : σ y = τ y
  · simp only [ite_eq_right (k he),ite_eq_right h,ite_eq_left he,mul_zero]
  simp [h,he]

def jumpAt (x : Site n) : Glyph n → ℝ
  | .inl a => jump x a
  | .inr _ => 0

def valueAt (m ν : ℕ) (u : Site n → ℝ) (x : Site n) : Glyph n → ℝ → ℝ
  | .inl a => tipFactor m ν x (some (dst a,src a))
  | .inr y => fun v => if x = y then diagRate m ν (u x) v else 1

theorem onSite_action (ν : ℕ) (u : Site n → ℝ) (x : Site n) (a : Glyph n) (r : Digit m)
    (g : ℝ → ℝ) : ∑ b : Digit m, onSite m ν u x a r b * g b.val =
      valueAt m ν u x a r.val * g ((r.val:ℝ) + jumpAt x a) := by
  rcases a with a|y
  · exact end_action ν x (some (dst a,src a)) r g
  by_cases he : x = y <;> simp [onSite,here,he,valueAt,jumpAt,Matrix.one_apply,diagonal_apply]

end QXY.Bose
