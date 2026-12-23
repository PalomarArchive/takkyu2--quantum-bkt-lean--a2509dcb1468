module

public import QXY.RescaleMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Applying the moment bound to arbitrary signed weights on a finite test space. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

variable {J : Type} {U : Finset J} {q : J → ℝ} {X : J → I → ℝ} {M : ℝ}
variable {F : Mark.Field I} {t : I → ℝ}

def MomentTest (U : Finset J) (q : J → ℝ) (X : J → I → ℝ)
    (S : Finset I) (w : I → ℝ) (M : ℝ) :=
  ∀ L : List I, (∀ j ∈ L, j ∈ S) →
    0 ≤ avg U q (fun A => chain (X A) L) ∧ avg U q (fun A => chain (X A) L) ≤ chain w L * M

theorem permute_draws (U : Finset J) (q : J → ℝ) (X : J → I → ℝ) (S : Finset I)
    (m : ℕ) (G : List I → ℝ) :
    avg U q (fun A => draws S (X A) m G) =
      draws S (fun _ => 1) m (fun L => G L*avg U q (fun A => chain (X A) L)) := by
  simp only [← avg_mul,draws_avg]
  refine avg_congr fun A _ => ?_
  have h := draws_weight S (X A) (fun _ => 1) G m
  simp only [mul_one] at h
  simpa only [mul_comm (G _)] using h

def rowVal (S : Finset I) (b : I → I → ℝ) (w : I → ℝ) (i : I) :=
  avg S w (b i)

def rawSlope (S : Finset I) (b : I → I → ℝ) (w : I → ℝ) (i : I) (m : ℕ) :=
  rowVal S b w i ^ (m+1) +
    ((m:ℝ)+1)*avg S w (fun j => b j i * rowVal S b w j ^ m)

theorem raw_exact (S : Finset I) (b : I → I → ℝ) (w : I → ℝ) (i : I) (m : ℕ) :
    rawSlope S b w i m = draws S w (m+1) (mixed b i) := by
  unfold mixed
  simp only [draws_add,pivot_mean,chain_moment,rowVal,rawSlope]

theorem MomentTest.raw (h : MomentTest U q X S w M) (hp : Pattern S b e)
    (hi : i ∈ S) (hw : ∀ i, 0 < w i) (hm : 2 ≤ m) (hM : 0 ≤ M) :
    |avg U q (fun A => rawSlope S b (X A) i m)| ≤
      (∑ j ∈ S, w j)^(m+1) * (M*tariff (m+1)) := by
  simp only [raw_exact,permute_draws]
  exact hp.raw_bound hw hi (by omega) hM h

theorem MomentTest.scale (h : MomentTest U q X S w M) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    MomentTest U q (fun A j => f j * X A j) S w M := by
  intro L hl
  have ha : 0 ≤ chain f L ∧ chain f L ≤ 1 := by
    clear hl
    induction L with
    | nil => exact ⟨zero_le_one,le_rfl⟩
    | cons j L ih =>
      rw [chain]
      exact ⟨mul_nonneg (hf j).1 ih.1,(mul_le_of_le_one_left ih.1 (hf j).2).trans ih.2⟩
  simp only [← chain_prod,avg_mul]
  obtain ⟨h₁,h₂⟩ := h L hl
  exact ⟨mul_nonneg ha.1 h₁,(mul_le_of_le_one_left h₁ ha.2).trans h₂⟩

end QXY.Cascade
