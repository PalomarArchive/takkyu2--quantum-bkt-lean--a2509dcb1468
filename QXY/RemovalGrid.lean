module

public import QXY.PriceRoll
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lattice of rational coefficients for chronological erasure above the initial length. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}
variable {panel : Panel} {b₀ j₀ n₀ l₀ : ℕ}
namespace Book
variable {B₀ : Book} (R₀ : Book)


open RQ

def layer (k j : ℕ) := if j ≤ R₀.depth then priceAt R₀.erased (k-R₀.panel.span) j else 0
def retained (k j : ℕ) := money (R₀.layer k j)
def edge (k : ℕ) := R₀.panel.upper + (1/393:ℝ)*k
def cost (k : ℕ) := (59/100:ℝ)*k / exp (logAmp (R₀.edge k))

def removeOK (k j : ℕ) : Bool :=
  let z := R₀.panel.high + Panel.pitch*nat k
  let q := R₀.layer k j
  let p := R₀.layer (k-1) j
  q ≤ p && (Panel.inactive*nat k*nat q).sqr.below (((nat k-nat j)*nat p).sqr*z.rad)

def eraseRow (k : ℕ) := scan (R₀.removeOK k) (R₀.depth+1)

structure Deletion (R₀ : Book) : Prop where
  stop : R₀.panel.span ≤ R₀.long
  valid : R₀.edge R₀.long < 1
  low : ∀ j ≤ R₀.depth, R₀.layer R₀.panel.span j ≤ R₀.credit 0 j
  endCut : ∀ j ≤ R₀.panel.span, R₀.panel.top j ≤ R₀.depth
  rows : ∀ k, R₀.panel.span < k → k ≤ R₀.long → R₀.eraseRow k = true

theorem edge_nn (hp : R₀.panel.Pass) (k : ℕ) : 0 ≤ R₀.edge k :=
  add_nonneg hp.nn (by positivity)

theorem edge_mono (hk : k₀ ≤ n₀) : R₀.edge k₀ ≤ R₀.edge n₀ :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by norm_num))

theorem debit_step (hp : R₀.panel.Pass) (hc : R₀.Deletion) (hdp : R₀.depth ≤ R₀.panel.span) (hk : R₀.panel.span < k₀)
    (hl : k₀ ≤ R₀.long) (hj : j₀ ≤ R₀.depth) :
    R₀.retained k₀ j₀ ≤ R₀.retained (k₀-1) j₀ ∧
    R₀.cost k₀*R₀.retained k₀ j₀ ≤ (k₀-(j₀:ℝ))*R₀.retained (k₀-1) j₀ := by
  have ht := scan_spec (p:=R₀.removeOK k₀) (hc.rows _ hk hl) (m:=j₀) (by omega)
  simp only [removeOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  refine ⟨money_le ht.1,?_⟩
  have hz : |R₀.edge k₀| < 1 := by
    rw [abs_of_nonneg (R₀.edge_nn hp _)]
    exact (R₀.edge_mono hl).trans_lt hc.valid
  have he := ((Panel.seedQ.mul (whole k₀)).mul (whole (R₀.layer k₀ j₀))).sqr.le
    (((((whole k₀).sub (whole j₀)).mul (whole (R₀.layer (k₀-1) j₀))).sqr).mul
      (R₀.panel.highQ.add (Panel.meshQ.mul (whole k₀))).rad) ht.2
  have hh : 0 ≤ ((k₀:ℝ)-j₀)*R₀.layer (k₀-1) j₀ := by
    have hy : j₀ ≤ k₀ := by omega
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hy)) (Nat.cast_nonneg _)
  change _ ≤ _ * (1-R₀.edge k₀^2) at he
  rw [← amp_square hz,← mul_pow] at he
  have hd := le_of_sq_le_sq he (mul_nonneg hh (exp_pos _).le)
  rw [cost,retained,retained,money,money,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ price_pos.le
  rwa [div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]

end Book

end QXY.Cascade
