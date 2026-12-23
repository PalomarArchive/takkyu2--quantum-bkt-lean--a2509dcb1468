module

public import QXY.Pushed
public import QXY.PinRates
public import QXY.Touch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! How a single hopping term transforms when one or both endpoints are prepared. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}
  {c : ℝ} {A : Op m n}

def fixed (m : ℕ) (V : Finset (Site n)) := (pin m).exhibit V

theorem fixed_diag (V : Finset (Site n)) (σ τ : State m n) :
    (1 : Op m n) σ τ ≤ (fixed m V).input σ τ := by
  rw [fixed,Mixer.exhibit_input,tensor,Matrix.of_apply,Matrix.one_apply,pin_one]
  split
  · subst τ
    exact le_of_eq (by rw [prod_eq_one (fun i _ => by split <;> simp [flatOp])])
  exact prod_nonneg fun x _ => by split <;> first | exact positive_one _ _ | exact zero_le_one

theorem pin_trivial (ha : a ∉ incident V) (m : ℕ) :
    (fixed m V).input * hop m a = (fixed m V).pull (hop m a) := by
  rw [fixed,hop_tensor,Mixer.exhibit_pull,Mixer.exhibit_input,tensor_mul]
  rw [touch_iff,not_or] at ha
  congr 1; funext x
  by_cases hx : x ∈ V
  · rw [local_away m x a (fun h => ha.2 (h ▸ hx)) (fun h => ha.1 (h ▸ hx))]
    simp [hx,Mixer.input]
  simp [hx]

theorem pin_both (hs : src a ∈ V) (hd : dst a ∈ V) (m : ℕ) :
    (fixed m V).pull (hop m a) = spin m^2 • (fixed m V).input := by
  let p := fun x : Site n => (if src a = x then spin m else 1)*(if dst a = x then spin m else 1)
  have he (x : Site n) : (if x ∈ V then (pin m).pull (localHop m x a) else localHop m x a) =
      p x • (if x ∈ V then (pin m).input else (1 : LocalOp m)) := by
    by_cases hx : x = src a
    · subst x
      simp only [p,hs,ite_true,ite_eq_right (src_ne_dst a).symm,mul_one,local_src,pin_lower,pin_one]
    by_cases h : x = dst a
    · subst x
      simp only [p,hd,ite_true,ite_eq_right (src_ne_dst a),one_mul,local_dst,pin_raise,pin_one]
    rw [local_away _ _ _ h hx]
    simp [p,Ne.symm h,Ne.symm hx,Mixer.input]
  ext σ τ
  rw [fixed,hop_tensor,Mixer.exhibit_pull,Mixer.exhibit_input]
  simp only [he,tensor,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,p,
    Fintype.prod_ite_eq,sq]

theorem local_nn (m : ℕ) (x : Site n) (a : Arc n) : PositiveEntries (localHop m x a) := by
  by_cases hx : x = src a
  · subst x; rw [local_src]; exact (plus_nn _).transpose
  by_cases hd : x = dst a
  · subst x; rw [local_dst]; exact plus_nn _
  rw [local_away m x a hd hx]; exact positive_one

def scale (r : Rates m) (x : Site n) (a : Arc n) : ℝ :=
  (if src a = x then r.scale else 1)*(if dst a = x then r.scale else 1)

theorem scale_ge (r : Rates m) (x : Site n) (a : Arc n) : 1 ≤ scale r x a := by
  unfold scale
  apply one_le_mul_of_one_le_of_one_le <;> split <;> first | exact r.ge | exact le_rfl

theorem pin_local (r : Rates m) (a : Arc n) (x : Site n) (i j : Digit m) :
    (flatOp m*localHop m x a) i j ≤ scale r x a * (pin m).pull (localHop m x a) i j := by
  have hh := r.cover
  by_cases hx : x = src a
  · subst x
    simpa only [local_src,scale,ite_true,ite_eq_right (src_ne_dst a).symm,mul_one,pin_lower,
      Matrix.smul_apply,smul_eq_mul,flatOp,Matrix.of_apply] using (flat_fall i j).trans hh
  by_cases h : x = dst a
  · subst x
    simpa only [local_dst,scale,ite_true,ite_eq_right (src_ne_dst a),one_mul,mul_one,pin_raise,
      Matrix.smul_apply,smul_eq_mul,flatOp,Matrix.of_apply] using (flat_rise i j).trans hh
  rw [local_away _ _ _ h hx,mul_one,← Mixer.input,pin_one]
  simpa only [flatOp,Matrix.of_apply,mul_one] using scale_ge r x a

theorem pin_rate (r : Rates m) (a : Arc n) (V : Finset (Site n)) (σ τ : State m n) :
    ((fixed m V).input * hop m a) σ τ ≤
      ((r.scale:ℝ)^2 • (fixed m V).pull (hop m a)) σ τ := by
  have he : (r.scale:ℝ)^2 = ∏ x, scale r x a := by
    simp only [scale,prod_mul_distrib,Fintype.prod_ite_eq,sq]
  rw [fixed,hop_tensor,Mixer.exhibit_pull,Mixer.exhibit_input,tensor_mul,he,
    Matrix.smul_apply,smul_eq_mul,tensor,tensor,Matrix.of_apply,Matrix.of_apply,← prod_mul_distrib,
    pin_one]
  refine prod_le_prod₀ (fun x _ => ?_) fun x _ => ?_
  · apply PositiveEntries.mul _ (local_nn _ _ _) _ _
    split
    · exact fun _ _ => zero_le_one
    exact positive_one
  by_cases h : x ∈ V
  · rw [ite_eq_left h,ite_eq_left h]
    exact pin_local r _ _ _ _
  rw [ite_eq_right h,ite_eq_right h,one_mul]
  exact le_mul_of_one_le_left (local_nn ..) (scale_ge r x a)

end QXY.Polar
