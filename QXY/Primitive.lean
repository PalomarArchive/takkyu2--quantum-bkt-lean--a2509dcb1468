module

public import QXY.PatchGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A primitive of the rotated current on a simply connected square. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n r : ℕ} {v : Stream n} {c : Site n} {i j : ℤ} {B : ℝ}

def accum (a : ℤ → ℝ) : ℤ → ℝ
  | .ofNat k => ∑ l ∈ range k, a (l+1)
  | .negSucc k => -∑ l ∈ range (k+1), a (-(l:ℤ))

@[simp] theorem accum_zero (a : ℤ → ℝ) : accum a 0 = 0 := by
  change (∑ l ∈ range 0, a (l+1)) = 0
  simp

theorem accum_step (a : ℤ → ℝ) (i : ℤ) : accum a i - accum a (i-1) = a i := by
  cases i with
  | ofNat i =>
    cases i with
    | zero => change accum a 0 - (-∑ l ∈ range 1, a (-(l:ℤ))) = a 0; simp
    | succ i =>
      rw [show Int.ofNat (i+1)-1 = Int.ofNat i from by simp]
      change (∑ l ∈ range (i+1), a (l+1)) - (∑ l ∈ range i, a (l+1)) = a ((i+1:ℕ):ℤ)
      rw [sum_range_succ,add_sub_cancel_left,Nat.cast_add,Nat.cast_one]
  | negSucc i =>
    change -(∑ l ∈ range (i+1), a (-(l:ℤ))) - (-(∑ l ∈ range (i+1+1), a (-(l:ℤ)))) =
      a (-((i+1:ℕ):ℤ))
    rw [sum_range_succ (n:=i+1)]
    ring

theorem accum_le {a : ℤ → ℝ} (ha : ∀ l : ℤ, l.natAbs ≤ r → |a l| ≤ B)
    (hb : 0 ≤ B) (hi : i.natAbs ≤ r) : |accum a i| ≤ r * B := by
  cases i with
  | ofNat k =>
    change k ≤ r at hi
    change |∑ l ∈ range k, a (l+1)| ≤ _
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => B) ?_).trans ?_)
    · intro l hl
      exact ha _ (by have := mem_range.mp hl; omega)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (k:ℝ) ≤ r) hb
  | negSucc k =>
    change |-(∑ l ∈ range (k+1), a (-(l:ℤ)))| ≤ _
    rw [abs_neg]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => B) ?_).trans ?_)
    · intro l hl
      exact ha _ (by have := mem_range.mp hl; omega)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi : ((k+1:ℕ):ℝ) ≤ r) hb

def integral (v : Stream n) (c : Site n) (i j : ℤ) :=
  accum (fun t => -v (spot c t 0,true)) i + accum (fun t => v (spot c i t,false)) j

def Solenoidal (v : Stream n) (c : Site n) (r : ℕ) :=
  ∀ x, dist c x ≤ r → source x v = 0

theorem horizontal (v : Stream n) (c : Site n) (i j : ℤ) :
    integral v c i j - integral v c i (j-1) = v (spot c i j,false) := by
  rw [integral,integral,add_sub_add_left_eq_sub,accum_step]

theorem vertical (h : Solenoidal v c r) (hi : i.natAbs ≤ r) (hj : j.natAbs ≤ r) :
    integral v c (i-1) j - integral v c i j = v (spot c i j,true) := by
  refine line_propagate (P:=fun b => integral v c (i-1) b - integral v c i b =
    v (spot c i b,true)) ?_ (fun b hb _ => ?_) j hj
  · simp only [integral,accum_zero,add_zero]
    rw [← neg_sub,accum_step,neg_neg]
  have he := h _ (spot_dist c hi hb)
  simp only [source,LinearMap.coe_mk,AddHom.coe_mk,spot_left,spot_down] at he
  constructor <;> intro <;> linarith [horizontal v c i b,horizontal v c (i-1) b]

theorem integral_le (hv : ∀ e : Bond n, dist c e.1 ≤ r → |v e| ≤ B)
    (hb : 0 ≤ B) (hi : i.natAbs ≤ r) (hj : j.natAbs ≤ r) :
    |integral v c i j| ≤ 2 * r * B := by
  rw [integral]
  refine (abs_add_le ..).trans ((add_le_add (accum_le ?_ hb hi) (accum_le ?_ hb hj)).trans_eq
    (by ring))
  · intro l hl
    rw [abs_neg]
    exact hv _ (spot_dist c hl (by simp))
  exact fun l hl => hv _ (spot_dist c hi hl)

def chart (v : Stream n) (c : Site n) (r : ℕ) (x : Site n) : ℝ :=
  if h : dist c x ≤ r then integral v c (spot_surj h).choose (spot_surj h).choose_spec.choose
  else 0

theorem chart_spot (v : Stream n) (c : Site n) (h : r+r < side n)
    (hi : i.natAbs ≤ r) (hj : j.natAbs ≤ r) :
    chart v c r (spot c i j) = integral v c i j := by
  have hd := spot_dist c hi hj
  rw [chart,dite_eq_left hd]
  obtain ⟨ha,hb,he⟩ := (spot_surj hd).choose_spec.choose_spec
  obtain ⟨he₁,he₂⟩ := spot_unique h ha hb hi hj he
  exact congrArg₂ (integral v c) he₁ he₂

theorem chart_le (hv : ∀ e : Bond n, dist c e.1 ≤ r → |v e| ≤ B)
    (hb : 0 ≤ B) (x : Site n) : |chart v c r x| ≤ 2 * r * B := by
  rw [chart]
  split
  · next hx =>
      obtain ⟨ha,hb',_⟩ := (spot_surj hx).choose_spec.choose_spec
      exact integral_le hv hb ha hb'
  rw [abs_zero]
  positivity

theorem chart_rot (h : Solenoidal v c r) (hr : r+r < side n) {e : Bond n}
    (he : dist c e.1 + 1 ≤ r) : rot n (chart v c r) e = v e := by
  rcases e with ⟨x,a⟩
  change dist c x + 1 ≤ r at he
  obtain ⟨i,j,hi,hj,rfl⟩ := spot_surj (show dist c x ≤ r-1 by omega)
  have h₁ : i.natAbs ≤ r := by omega
  have h₂ : j.natAbs ≤ r := by omega
  rw [rot_at]
  cases a
  · rw [tailH,headH,spot_down,chart_spot v c hr h₁ h₂,chart_spot v c hr h₁ (by omega)]
    exact horizontal v c i j
  rw [tailV,headV,spot_left,chart_spot v c hr h₁ h₂,chart_spot v c hr (by omega) h₂]
  exact vertical h h₁ h₂

end QXY.Dipole
