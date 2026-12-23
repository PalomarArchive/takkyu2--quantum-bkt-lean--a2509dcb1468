module

public import QXY.PasteCharts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational test heights have a common denominator on the entire covering space. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open QXY.Rough
variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {p : ℤ} {A : Finset (Site n)} {c d : Site n} {e : Edge} {q : Bond n}


structure Usable (n : ℕ) (f : Sheet) : Prop where
  rat : Simple f
  rise : Direction n f
  bound : ∃ L, 0 ≤ L ∧ Slope f L

theorem Usable.subtract (hg : Usable n g) (hf : Usable n f) (hh : Lifted n 0 f)
    (ha : Ratio a) : Usable n (g-a • f) := by
  refine ⟨fun x => (hg.rat x).sub (ha.mul (hf.rat x)),hg.rise.sub_zero hh _,?_⟩
  obtain ⟨L,hL,hg⟩ := hg.bound
  obtain ⟨M,hM,hf⟩ := hf.bound
  refine ⟨L+|a| * M,by positivity,fun x y => ?_⟩
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [sub_sub_sub_comm,← mul_sub,mul_add,mul_left_comm (sep x y:ℝ) |a|]
  exact (abs_sub _ _).trans (add_le_add (hg x y)
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf x y) (abs_nonneg _)))

def OnGrid (d : ℕ) (a : ℝ) := ∃ k : ℤ, a = (k:ℝ)/d

theorem Ratio.onGrid (ha : Ratio a) : ∃ d, 0 < d ∧ OnGrid d a := by
  obtain ⟨q,rfl⟩ := ha
  exact ⟨q.den,q.den_pos,q.num,Rat.cast_def q⟩

theorem OnGrid.scale (ha : OnGrid m a) (hh : 0 < h) : OnGrid (m*h) a := by
  obtain ⟨k,rfl⟩ := ha
  refine ⟨k*h,?_⟩
  push_cast
  rw [mul_div_mul_right _ _ (by positivity)]

theorem common_den {I : Type} {S : Finset I} (v : I → ℝ)
    (hs : ∀ i ∈ S, Ratio (v i)) : ∃ d, 0 < d ∧ ∀ i ∈ S, OnGrid d (v i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨m,hm,hh⟩ := (hs i (mem_insert_self ..)).onGrid
    obtain ⟨d,hd,h⟩ := ih fun j hj => hs j (mem_insert_of_mem hj)
    refine ⟨m*d,Nat.mul_pos hm hd,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hh.scale hd
    rw [Nat.mul_comm]
    exact (h j hj).scale hm

theorem grids {S : Finset Sheet} (hs : ∀ f ∈ S, Usable n f) :
    ∃ d, 0 < d ∧ ∀ f ∈ S, Grid d f := by
  obtain ⟨d,hd,hh⟩ := common_den (S:=S ×ˢ (univ : Finset (Site n)))
    (fun j => j.1 (pick j.2)) (fun j hj => (hs _ (mem_product.mp hj).1).rat _)
  have hn : 0 < side n := by unfold side; omega
  refine ⟨d*side n,Nat.mul_pos hd hn,?_⟩
  intro f hf x
  obtain ⟨p,hp⟩ := (hs f hf).rise
  let j := pick (project n x)
  obtain ⟨k,hk⟩ := hh (f,project n x) (mem_product.mpr ⟨hf,mem_univ _⟩)
  change f j = _ at hk
  have he := lifted_equal hp (project_pick (project n x)).symm
  change f x = f j + _ at he
  refine ⟨k*side n+p*(x.2-j.2)*d,?_⟩
  rw [he,hk]
  unfold j
  push_cast
  field_simp

end QXY.Rings
