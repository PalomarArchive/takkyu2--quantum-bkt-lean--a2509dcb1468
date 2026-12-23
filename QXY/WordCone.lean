module

public import QXY.Relabel
import Mathlib.Tactic.Positivity

/-! Closing a family of trace-positive words under products, sums and heat evolution. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator

namespace QXY

variable {D L X I : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

def TraceGood (F : L → Mat D ℂ) : Prop := ∀ w : List L, RealNN (w.map F).prod.trace

def siteLetter (F : L → Mat D ℂ) (a : X × L) := atSlot a.1 (F a.2)

theorem site_word (F : L → Mat D ℂ) (w : List (X × L)) :
    ∃ f : X → List L, (w.map (siteLetter F)).prod = tensor (fun x => ((f x).map F).prod) := by
  induction w with
  | nil => exact ⟨fun _ => [],tensor_one.symm⟩
  | cons a w ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨fun x => if x = a.1 then a.2 :: f x else f x,?_⟩
    rw [List.map_cons,List.prod_cons,hf]
    change tensor (here a.1 (F a.2)) * _ = _
    rw [tensor_mul]
    congr 1
    funext x
    by_cases he : x = a.1 <;> simp [here,he]

theorem TraceGood.site {F : L → Mat D ℂ} (h : TraceGood F) :
    TraceGood (siteLetter (X := X) F) := by
  intro w
  obtain ⟨f,hf⟩ := site_word F w
  rw [hf,tensor_trace]
  exact realNN_prod fun _ _ => h _

def TraceTest (F : L → Mat D ℂ) (P : Mat D ℂ) : Prop :=
  ∀ w : List L, RealNN (P * (w.map F).prod).trace

def Generated (F : L → Mat D ℂ) (M : Mat D ℂ) : Prop :=
  ∀ P, TraceTest F P → TraceTest F (P*M)

variable {F : L → Mat D ℂ} {A B : Mat D ℂ}

theorem Generated.letter (l : L) : Generated F (F l) := by
  intro P h w
  rw [mul_assoc]
  exact h (l::w)

theorem Generated.site {F : L → Mat D ℂ} (x : X) (l : L) :
    Generated (siteLetter F) (atSlot x (F l)) := Generated.letter (x,l)

theorem Generated.one : Generated F 1 := by intro P h; rwa [mul_one]

theorem Generated.mul (ha : Generated F A) (hb : Generated F B) : Generated F (A*B) := by
  intro P h
  rw [← mul_assoc]
  exact hb _ (ha _ h)

theorem Generated.pow (ha : Generated F A) (n : ℕ) : Generated F (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem Generated.add (ha : Generated F A) (hb : Generated F B) : Generated F (A+B) := by
  intro P h w
  rw [mul_add,add_mul,trace_add]
  exact (ha P h w).add (hb P h w)

theorem Generated.sum {M : I → Mat D ℂ} {s : Finset I} (h : ∀ i ∈ s, Generated F (M i)) :
    Generated F (∑ i ∈ s, M i) := by
  intro P hp w
  rw [Finset.mul_sum,Finset.sum_mul,trace_sum]
  exact realNN_sum fun i hi => h i hi P hp w

theorem Generated.smul {c : ℂ} (hc : RealNN c) (ha : Generated F A) :
    Generated F (c • A) := by
  intro P h w
  rw [Matrix.mul_smul, Matrix.smul_mul,trace_smul,smul_eq_mul]
  exact hc.mul (ha _ h w)

theorem RealNN.limit {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → ℂ} {z : ℂ}
    (h : Tendsto f l (𝓝 z)) (g : ∀ i, RealNN (f i)) : RealNN z := by
  refine ⟨z.re, ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h)
    (Eventually.of_forall fun i => (g i).re), Complex.ext rfl ?_⟩
  exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp h)
    (tendsto_const_nhds.congr (fun i => (g i).im.symm))

theorem Generated.expPos (ha : Generated F A) : Generated F (exp A) := by
  intro P h w
  have hs := ((((exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_left P).mul_right
    ((w.map F).prod)).matrix_trace)
  refine RealNN.limit hs (fun s => realNN_sum fun l _ => ?_)
  exact Generated.smul (c := (l.factorial:ℂ)⁻¹)
    ⟨(l.factorial:ℝ)⁻¹, by positivity,by simp⟩ (ha.pow l) P h w

theorem Generated.trace (ha : Generated F A) (h : TraceGood F) : RealNN A.trace := by
  have ht : TraceTest F 1 := by intro w; rw [one_mul]; exact h w
  simpa using ha 1 ht []

end QXY
