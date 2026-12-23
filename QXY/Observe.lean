module

public import QXY.TestLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from scripts to all thermal words against an arbitrary background. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Filter Topology

variable {m n d : ℕ} (p : Settings) (E : Background m n)

abbrev Test (E : Background m n) := E.Index → List (Arc n) → Prop

def observe (a : ℝ) (E : Background m n) (F : Test E) :=
  ∑' i, E.wt i * ∑' t : Term n, stepEntry a (E.first i) (E.last i) t * bit (F i (word t))

def amount (a : ℝ) (E : Background m n) := observe a E (fun _ _ => True)

def passed (E : Background m n) (i : E.Index) (u : List (Arc n)) := winds (E.offset i) u

def readAt (F : Test E) (z : Trial E d) := F z.1 (reading z.2)

theorem observed (F : Test E) :
    Tendsto (fun d => ∑' z : Trial E d, raw p E z * bit (readAt E F z)) atTop
      (𝓝 (observe (sliceTime p m) E F)) := by
  have hw := E.law
  have he := tendsto_tsum_of_dominated_convergence
    (f := fun d i => E.wt i * output p.t (gateTest (E.first i) (E.last i) (F i)) d)
    (g := fun i => E.wt i * ∑' t : Term n, stepEntry (sliceTime p m) (E.first i) (E.last i) t *
      bit (F i (word t)))
    (hw.sum.mul_right (expense p n))
    (fun i => (output_limit p (E.first i) (E.last i) (F i)).const_mul _)
    (Eventually.of_forall fun d i => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw.nn i)]
      exact mul_le_mul_of_nonneg_left (output_bound ..) (hw.nn i))
  refine he.congr fun d => ?_
  rw [((raw_weight p E d).mask (readAt E F)).sum.tsum_prod]
  simp only [raw,readAt,output,gateTest,read_normalized,mul_assoc,tsum_mul_left]

theorem amount_limit :
    Tendsto (fun d => ∑' z : Trial E d, raw p E z) atTop (𝓝 (amount (sliceTime p m) E)) := by
  simpa only [readAt,bit_true trivial,mul_one,amount] using observed p E (fun _ _ => True)

theorem wind_limit :
    Tendsto (fun d => ∑' z : Trial E d, raw p E z * bit (nonzero E z)) atTop
      (𝓝 (observe (sliceTime p m) E (passed E))) :=
  observed p E (passed E)

def StrictLight (a : ℝ) (E : Background m n) (F : Site n → Test E) :=
  ∀ S : Finset (Site n), S.Nonempty →
    observe a E (fun i u => ∀ x ∈ S, F x i u) < tiny^S.card * amount a E

theorem light_eventually (F : Site n → Test E)
    (h : StrictLight (sliceTime p m) E F) :
    ∀ᶠ d in atTop, Light (raw (d := d) p E) (fun x => readAt E (F x)) := by
  unfold Light
  rw [eventually_all]
  intro S
  rcases S.eq_empty_or_nonempty with hs|hs
  · subst S
    exact Eventually.of_forall fun d => by simp [AllIn,bit]
  apply Eventually.mono ((observed p E (fun i u => ∀ x ∈ S, F x i u)).eventually_lt
    ((amount_limit p E).const_mul _) (h S hs))
  exact fun _ hh => hh.le

def frequency (a : Arc n) (u : List (Arc n)) :=
  (u.map fun b => if b = a then (1:ℕ) else 0).sum

theorem frequency_reading (a : Arc n) (s : Script n d) :
    frequency a (reading s) = (s a).1 := by
  rw [frequency,reading_sum]
  simp

def exceptional (E : Background m n) (x : Site n) : Test E :=
  fun i _ => ¬Central m (E.first i x).val

def excess (p : Settings) (E : Background m n) (x : Site n) : Test E :=
  fun _ u => ¬∀ a, hit x a → frequency a u ≤ p.K

theorem exact_wind {k : ℕ} (E : Background m (sample k)) (hl : Large p m)
    (h : 0 < amount (sliceTime p m) E)
    (he : StrictLight (sliceTime p m) E (exceptional E))
    (ho : StrictLight (sliceTime p m) E (excess p E)) :
    amount (sliceTime p m) E ≤ 4 * observe (sliceTime p m) E (passed E) := by
  refine le_of_tendsto_of_tendsto (amount_limit p E)
    ((wind_limit p E).const_mul _) ?_
  filter_upwards [(amount_limit p E).eventually (lt_mem_nhds h),
    light_eventually p E _ he,light_eventually p E _ ho] with d hm ht hu
  apply layer_wind p E hl hm ht
  have hf : overflow (d := d) p E = fun x => readAt E (excess p E x) := by
    funext x z
    simp only [excess,readAt,frequency_reading,overflow,Few]
  rw [hf]; exact hu

end QXY.Ray
