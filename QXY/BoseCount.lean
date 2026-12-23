module

public import QXY.HotCost
public import QXY.Routes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Union bound over directed witnesses in the full word alphabet. No ceiling enters the bound. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {m n ν k : ℕ} {β r s C Y : ℝ} {B : Op m n} {I : Type} [Fintype I]

theorem count_paths (h : ν ≤ m+1) (hb : 0 < β) (hh : Hot ν β) (ht : Test β B r)
    (hs : Height m ν s) (hC : 0 ≤ C) (v : I → List (Arc n)) (hv : ∀ i, (v i).length = k)
    (f : I → Arc n → ℝ) (hf : ∀ i, SmallFlux (f i))
    {g : Page n → ℝ} (hsum : HasSum g Y)
    (hw : ∀ p, 0 < g p → ∃ i, (v i).Nodup ∧ v i ⊆ hops p ∧
      g p ≤ C * (contribution ν s β (standard n) B p * Real.exp (fieldSum (f i) (hops p)))) :
    Y ≤ Fintype.card I * (2 * C * r * partition m n ν β) * (1/8 : ℝ)^k := by
  let w (i : I) := amplified β (f i) (v i)
  have hn (p : Page n) (i : I) : 0 ≤ marked ν s β B (f i) (v i) p :=
    marked_nn hs hb.le ht.pos (f i) (v i) p
  have hu (p : Page n) : 16^k * g p ≤ ∑ i, C * marked ν s β B (f i) (v i) p := by
    by_cases he : 0 < g p
    · obtain ⟨i,h₁,h₂,h₃⟩ := hw p he
      have he' := marked_get hs hb.le ht.pos (f i) h₁ h₂
      rw [hv] at he'
      refine (mul_le_mul_of_nonneg_left h₃ (by positivity : (0 : ℝ) ≤ 16 ^ k)).trans ?_
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left he' hC).trans
        (single_le_sum (f := fun j => C * marked ν s β B (f j) (v j) p)
          (fun j _ => mul_nonneg hC (hn p j)) (mem_univ i))
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp he)).trans
        (sum_nonneg fun j _ => mul_nonneg hC (hn p j))
  have he : (16:ℝ)^k * Y ≤ ∑ i, C * (exp (liftBox m ν β (w i)) * B).trace :=
    hasSum_le hu (hsum.mul_left _) (hasSum_sum (s := univ)
      fun i _ => (marked_sum hs hb.le ht.pos (f i) (v i)).mul_left C)
  have h' (i : I) : C * (exp (liftBox m ν β (w i)) * B).trace ≤
      C * (r * (2 * 2^k * partition m n ν β)) := by
    have hg := hot_trace h hb ht (hf i) (v i) hh
    rw [hv] at hg
    exact mul_le_mul_of_nonneg_left hg hC
  have w' := he.trans (sum_le_sum (s := univ) fun i _ => h' i)
  rw [sum_const,card_univ,nsmul_eq_mul] at w'
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 16^k)
  refine w'.trans_eq ?_
  rw [mul_comm ((16:ℝ)^k),mul_assoc _ ((1/8 : ℝ)^k),← mul_pow,
    show (1/8 : ℝ) * 16 = 2 by norm_num]
  ring

theorem hot_exists (ν : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ β, 0 < β → β ≤ b → Hot ν β := by
  refine ⟨min ((1/1024)/(100000000+(ν:ℝ))) ((1/1024)^2),by positivity,fun β hb he => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  have ht := (le_div_iff₀ (by positivity : (0:ℝ) < 100000000+ν)).mp h₁
  have hs := Real.sqrt_le_iff.mpr ⟨(by norm_num : (0:ℝ) ≤ 1/1024),h₂⟩
  have hr : β*(1/Real.sqrt β) = Real.sqrt β := by
    rw [mul_one_div,div_eq_iff (Real.sqrt_pos.2 hb).ne',← sq,Real.sq_sqrt hb.le]
  unfold Hot scale
  linarith

end QXY.Bose
