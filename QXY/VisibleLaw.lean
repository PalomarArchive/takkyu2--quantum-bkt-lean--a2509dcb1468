module

public import QXY.MergeLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing the ordering grid at fixed volume and ceiling, for all winding events. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Matrix Filter Topology NormedSpace

variable {m n ν d : ℕ} {u : Site n → ℝ} {w : Arc n → ℝ} {a t : ℝ}

def played (ν : ℕ) (a : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) (q : Shot n)
    (σ τ : State m n) (p : Page n) :=
  prefactor n (room m ν) a p.1 * (run m ν (room m ν) u (script p) * endOp m ν q) σ τ *
    factor w (hops p)

theorem duration_nn (ν : ℕ) (ht : 0 ≤ t) : 0 ≤ duration ν t := mul_nonneg ht (by positivity)

theorem played_sum (ha : 0 ≤ a) (hu : Environment u w) (ν : ℕ)
    (q : Shot n) (σ τ : State m n) :
    HasSum (played ν a u w q σ τ) ((exp (a • field m ν u w) * endOp m ν q) σ τ) := by
  rw [Matrix.mul_apply]
  refine (hasSum_sum (s:=univ)
    (fun b _ => (ticket_sum (high_self m ν) ha hu.1 hu.2.2 σ b).mul_right
      (endOp m ν q b τ))).congr_fun fun p => ?_
  rw [played,Matrix.mul_apply,mul_sum,sum_mul]
  exact sum_congr rfl fun b _ => by rw [ticket]; ring

theorem played_weight (ha : 0 ≤ a) (hu : Environment u w) (ν : ℕ)
    (q : Shot n) (σ τ : State m n) : Weight (played ν a u w q σ τ) :=
  ⟨fun _ => mul_nonneg (mul_nonneg (prefactor_nn ha ..)
    ((run_nn (high_self m ν) hu.1 _).mul (endOp_nn m ν q) σ τ)) (factor_nn hu.2.2 _),
    (played_sum ha hu ..).summable⟩

theorem read_price (ν : ℕ) (t : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) (q : Shot n)
    (σ τ : State m n) (i : Bool) (F : ℤ → Prop) (p : Page n) :
    poisson t p.1 * screened ν t u w q σ τ i F (script p) =
      played ν (duration ν t) u w q σ τ p * bit (F (wind i (hops p))) := by
  have hr : rebate m ν t ^ Fintype.card (Site n) =
      Real.exp (-(duration ν t * shift n (room m ν))) := by
    rw [rebate,← Real.exp_nat_mul,shift]
    congr 1
    ring
  simp only [screened,readTest,draw,layer,hr,played,prefactor,hops,script,List.length_ofFn,
    Matrix.smul_apply,smul_eq_mul,poisson,duration,mul_pow]
  ring

def screenSum (ν : ℕ) (a : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) (q : Shot n)
    (σ τ : State m n) (i : Bool) (F : ℤ → Prop) :=
  ∑' p, played ν a u w q σ τ p * bit (F (wind i (hops p)))

theorem screen_limit (ht : 0 ≤ t) (hu : Environment u w)
    (ν : ℕ) (q : Shot n) (σ τ : State m n) (i : Bool) (F : ℤ → Prop) :
    Tendsto (output t (screened ν t u w q σ τ i F)) atTop
      (𝓝 (screenSum ν (duration ν t) u w q σ τ i F)) := by
  have hh := (played_weight (duration_nn ν ht) hu ν q σ τ).mask (fun p => F (wind i (hops p)))
  have hs := (page_series hh.nn).mp hh.sum.hasSum
  have he : HasSum (wordLevel t (screened ν t u w q σ τ i F))
      (screenSum ν (duration ν t) u w q σ τ i F) := by
    refine hs.congr_fun fun l => ?_
    rw [wordLevel,mul_sum]
    exact sum_congr rfl fun v _ => read_price ν t u w q σ τ i F ⟨l,v⟩
  rw [← he.tsum_eq]
  exact (draw_envelope hu ν t q σ τ _).limit ht

end QXY.Bose
