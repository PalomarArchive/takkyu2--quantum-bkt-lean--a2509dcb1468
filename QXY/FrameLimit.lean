module

public import QXY.FrameTest
public import QXY.GridEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take the grid limit at fixed volume and inverse temperature. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

open QXY.Ray QXY.Rough QXY.Pulse Filter Topology

variable {m n : ℕ} (E : Background m n) (hsize : Size m)
include hsize

def examine (a : ℝ) (F : E.Index → List (Arc n) → ℝ) :=
  ∑' i, E.wt i * ∑' t : Term n, stepEntry a (E.first i) (E.last i) t * F i (word t)

theorem examined (F : E.Index → List (Arc n) → ℝ) (hf : ∀ i u, 0 ≤ F i u)
    (hf' : ∀ i u, F i u ≤ 1) :
    Tendsto (fun d => ∑' z : TestGrid E d, film E z * F z.1 (book z.2)) atTop
      (𝓝 (examine E (duration m) F)) := by
  have hw := E.law
  have he := tendsto_tsum_of_dominated_convergence
    (f := fun d i => E.wt i * result (E.first i) (E.last i) (F i) d)
    (g := fun i => E.wt i * ∑' t : Term n, stepEntry (duration m) (E.first i) (E.last i) t *
      F i (word t))
    (hw.sum.mul_right (volumeCost n))
    (fun i => (result_limit (E.first i) (E.last i) (F i) (hf i) (hf' i) hsize).const_mul _)
    (Eventually.of_forall fun d i => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw.nn i)]
      exact mul_le_mul_of_nonneg_left (result_bound _ _ _ (hf i) (hf' i) d) (hw.nn i))
  refine he.congr fun d => ?_
  rw [((film_weight E d).test (fun z => hf z.1 (book z.2))
    (fun z => hf' z.1 (book z.2))).sum.tsum_prod]
  simp only [film,result,sampleValue,mul_assoc,tsum_mul_left]

theorem observed (F : Test E) :
    Tendsto (fun d => ∑' z : TestGrid E d, film E z * bit (scan E F z)) atTop
      (𝓝 (Ray.observe (duration m) E F)) :=
  examined E hsize (fun i u => bit (F i u)) (fun _ _ => bit_nn _) (fun _ _ => bit_le _)

theorem amount_limit :
    Tendsto (fun d => ∑' z : TestGrid E d, film E z) atTop (𝓝 (amount (duration m) E)) := by
  simpa only [scan,bit_true trivial,mul_one,amount] using observed E hsize (fun _ _ => True)

theorem wind_limit :
    Tendsto (fun d => ∑' z : TestGrid E d, film E z * bit (event E z)) atTop
      (𝓝 (Ray.observe (duration m) E (passed E))) :=
  observed E hsize (passed E)

def lossTest (S : Finset (Site n)) (i : E.Index) :=
  (cost m n).all S (E.first i) (E.last i)

omit hsize in
theorem joint_test {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (S : Finset (Site n)) :
    examine (exterior m n hc) a (lossTest (exterior m n hc) S) =
      (cost m n).joint a c S := by
  let F := cost m n
  let g (i : EnvIndex m n) := remWt c i * ∑' t, stepEntry a i.1.1 i.1.2 t *
    F.all S i.1.1 i.1.2 (word t)
  have hg (i : EnvIndex m n) : 0 ≤ g i := mul_nonneg ((rem_weight hc m n).nn i)
    (tsum_nonneg fun t => mul_nonneg ((step_weight ha ..).nn t) (F.all_nn ..))
  have hw (σ τ : State m n) := ((combined_weight ha hc σ τ).test
    (fun z => F.all_nn S σ τ (word z.2)) (fun z => F.all_le S σ τ (word z.2))).sum
  have hs : Summable g := by
    refine (summable_prod_of_nonneg hg).mpr ⟨fun x => ?_,(hasSum_fintype _).summable⟩
    have hh := (hw x.1 x.2).prod
    simp only [Ray.combined,mul_assoc,tsum_mul_left] at hh
    exact hh
  change (∑' i, g i) = F.joint _ _ _
  rw [hs.tsum_prod,tsum_fintype,Fintype.sum_prod_type,Polar.Loss.joint]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  rw [(hw σ τ).tsum_prod]
  simp only [g,remWt,Ray.combined,mul_assoc,tsum_mul_left]

def LicensedLoss :=
  ∀ S : Finset (Site n), Polar.Sparse S → S.Nonempty →
    examine E (duration m) (lossTest E S) < testRate^S.card * amount (duration m) E

theorem light_eventually (h : LicensedLoss E) :
    ∀ᶠ d in atTop, SmallLoss (film (d := d) E) (discount E) := by
  unfold SmallLoss
  rw [eventually_all]
  intro S
  by_cases hS : Polar.Sparse S
  · rcases S.eq_empty_or_nonempty with hs|hs
    · subst S
      exact Eventually.of_forall fun d _ => by simp [discount,Polar.Loss.all]
    apply Eventually.mono ((examined E hsize (lossTest E S)
      (fun _ _ => Polar.Loss.all_nn ..) (fun _ _ => Polar.Loss.all_le ..)).eventually_lt
      ((amount_limit E hsize).const_mul _) (h S hS hs))
    exact fun _ hh _ => hh.le
  exact Eventually.of_forall fun _ hs => (hS hs).elim

theorem exact_wind {P : Finset (Site n) → ℝ}
    (hP : Cluster.AdmissibleLaw testRate Mosaic.value P)
    (hh : Mosaic.Success P)
    (h : 0 < amount (duration m) E)
    (he : LicensedLoss E) :
    Mosaic.value * amount (duration m) E ≤ 4 * Ray.observe (duration m) E (passed E) := by
  refine le_of_tendsto_of_tendsto ((amount_limit E hsize).const_mul _)
    ((wind_limit E hsize).const_mul _) ?_
  filter_upwards [(amount_limit E hsize).eventually (lt_mem_nhds h),
    light_eventually E hsize he] with d hm ht
  exact layer_wind E hsize hP hh hm ht

end QXY.Weave
