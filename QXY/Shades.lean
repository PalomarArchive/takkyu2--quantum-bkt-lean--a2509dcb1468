module

public import QXY.DyedWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mix the path decomposition over boundary data, with quantitative control by the exceptional sites. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {n m ν d : ℕ} {p : Settings}

def process (p : Settings) (ν : ℕ) (E : Background m n) (q : Shot n) (z : Ray.Trial E d) :=
  joint ν p.t (standard n) (pureRate n) q E z

def shade (p : Settings) (ν : ℕ) (E : Background m n) (q : Shot n) (B : Finset (Site n))
    (z : Ray.Trial E d) := E.wt z.1 * dye p ν (E.first z.1) (E.last z.1) q B z.2

def irregular (p : Settings) (ν : ℕ) (E : Background m n) (x : Site n) (z : Ray.Trial E d) :=
  ¬ typical p ν (E.first z.1) z.2 x

def nontrivialTurn (E : Background m n) (i : Bool) (z : Ray.Trial E d) :=
  windsAt i (E.offset z.1) z.2

theorem process_weight (p : Settings) (ν : ℕ) (E : Background m n) (q : Shot n) (d : ℕ) :
    Weight (process (d:=d) p ν E q) :=
  joint_weight p.positive.le (default_env n) ν q E d

theorem shade_weight (h : Stable p ν) (hm : 2*ν ≤ m) (E : Background m n)
    (q : Shot n) (B : Finset (Site n)) (d : ℕ) : Weight (shade (d:=d) p ν E q B) := by
  have hn : ∀ z : Ray.Trial E d, 0 ≤ shade p ν E q B z :=
    fun _ => mul_nonneg (E.law.nn _) (dye_nn ..)
  refine ⟨hn,Summable.of_nonneg_of_le hn (fun z => ?_)
    ((process_weight p ν E q d).sum.mul_left 4)⟩
  rw [process,joint,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (dye_le h hm _ _ _ _ _) (E.law.nn _)

theorem shade_sum (h : Stable p ν) (hm : 2*ν ≤ m) (E : Background m n) (z : Ray.Trial E d) :
    ∑ B, shade p ν E none B z = process p ν E none z := by
  simp only [shade,← mul_sum,dye_sum h hm,siteMass,process,joint]

theorem shade_total (h : Stable p ν) (hm : 2*ν ≤ m) (E : Background m n) (q : Shot n) (d : ℕ) :
    ∑ B, ∑' z : Ray.Trial E d, shade p ν E q B z ≤
      4 * ∑' z : Ray.Trial E d, process p ν E q z := by
  have hh := hasSum_sum (s:=univ) fun B _ => (shade_weight h hm E q B d).sum.hasSum
  refine hasSum_le (fun z => ?_) hh ((process_weight p ν E q d).sum.hasSum.mul_left 4)
  simp only [shade,← mul_sum,process,joint]
  rw [mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (dye_total h hm _ _ _ _) (E.law.nn _)

theorem shade_bad (h : Stable p ν) (hm : 2*ν ≤ m) (E : Background m n)
    (S : Finset (Site n)) (z : Ray.Trial E d) :
    (∑ B, shade p ν E none B z * bit (S ⊆ B)) ≤ process p ν E none z *
      shock (irregular p ν E) (irregular p ν E) S z := by
  have he : shock (irregular p ν E) (irregular p ν E) S z =
      ∏ x ∈ S, damage p ν (E.first z.1) z.2 x := by
    simp only [shock,irregular,not_not,and_self,damage]
  simp only [shade,process,joint,mul_assoc (E.wt z.1),← mul_sum,he]
  exact mul_le_mul_of_nonneg_left (dye_bad h hm _ _ _ S) (E.law.nn _)

theorem shade_wind (h : Stable p ν) (hm : 2*ν ≤ m) (E : Background m n)
    (i : Bool) (d : ℕ) (B : Finset (Site n)) :
    loopFee i B * (∑' z : Ray.Trial E d, shade p ν E none B z) ≤
      3 * ∑' z : Ray.Trial E d, shade p ν E none B z * bit (nontrivialTurn E i z) := by
  have hh := shade_weight h hm E none B d
  have hg := hh.mask (nontrivialTurn E i)
  rw [hh.sum.tsum_prod,hg.sum.tsum_prod,← tsum_mul_left,← tsum_mul_left]
  refine (hh.sum.prod.mul_left _).tsum_le_tsum (fun k => ?_) (hg.sum.prod.mul_left _)
  simp only [shade,nontrivialTurn,mul_assoc,tsum_mul_left]
  rw [mul_left_comm (loopFee i B),mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (dye_wind h hm _ _ B i _ d) (E.law.nn k)

theorem shade_pair (h : Stable p ν) (hm : 2*ν ≤ m) (E : Background m n)
    (x : Site n) (d : ℕ) (B : Finset (Site n)) :
    pairFee x B * (∑' z : Ray.Trial E d, shade p ν E none B z) ≤
      (∑' z : Ray.Trial E d, shade p ν E (some (0,x)) B z) +
      (∑' z : Ray.Trial E d, shade p ν E (some (x,0)) B z) := by
  have hh (q : Shot n) := (shade_weight h hm E q B d).sum
  simp_rw [fun q => (hh q).tsum_prod]
  rw [← tsum_mul_left,← ((hh _).prod.tsum_add (hh _).prod)]
  refine ((hh _).prod.mul_left _).tsum_le_tsum (fun k => ?_) ((hh _).prod.add (hh _).prod)
  simp only [shade,tsum_mul_left]
  rw [mul_left_comm (pairFee x B),← mul_add]
  exact mul_le_mul_of_nonneg_left (dye_pair h hm _ _ B x d) (E.law.nn k)

end QXY.Bose
