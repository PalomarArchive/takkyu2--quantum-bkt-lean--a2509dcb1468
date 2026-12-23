module

public import QXY.FilmSpot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spectrum of a symmetric list of Gaussian atoms. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
variable {A B : List Dot} {o : Dot} {f g : Dot → ℝ}

def collect (A : List Dot) (f : Dot → ℝ) := ∑ i, f (A.get i)

theorem collect_nil (f : Dot → ℝ) : collect [] f = 0 := by simp [collect]
theorem collect_cons (A : List Dot) (o : Dot) (f : Dot → ℝ) :
    collect (o::A) f = f o + collect A f := by
  exact Fin.sum_univ_succ (n:=A.length) (fun i => f ((o::A).get i))

def twins : List Dot → List Dot
  | [] => []
  | o :: A => o :: o.mirror :: twins A

theorem twin_even (A : List Dot) (f : ℝ → ℝ) (x : ℝ) :
    collect (twins A) (fun o => f o.damp*o.light (-x)) =
      collect (twins A) (fun o => f o.damp*o.light x) := by
  induction A with
  | nil => simp [twins,collect_nil]
  | cons o A ih =>
    simp only [twins,collect_cons,ih,Dot.mirror_light,neg_neg]
    have ht : o.mirror.damp = o.damp := rfl
    rw [ht,add_left_comm]

structure Good (A : List Dot) : Prop where
  legal : ∀ o ∈ A, o.Proper
  some : A ≠ []

namespace Good
variable (p : Good A)
include p

theorem index (i : Fin A.length) : (A.get i).Proper := p.legal _ (List.get_mem ..)
theorem paired : Good (twins A) := by
  constructor
  · have h := p.legal
    clear p
    induction A with
    | nil => simp [twins]
    | cons o A ih =>
      have hh := h o (by simp)
      have hm : o.mirror.Proper := hh
      simp only [twins,List.forall_mem_cons]
      exact ⟨hh,hm,ih fun x hx => h x (by simp [hx])⟩
  cases A with
  | nil => exact (p.some rfl).elim
  | cons => simp [twins]

def film (p : Good A) : Pixel (Fin A.length) where
  δ i := (A.get i).damp
  v i := (A.get i).center
  a i := (A.get i).mass
  nn i := Dot.mass_nn _
  nz := by
    let i : Fin A.length := ⟨0,List.length_pos_iff.mpr p.some⟩
    refine ⟨i,?_⟩
    exact div_pos (by exact_mod_cast (p.index i).2.2) scale_pos
  pos i := Dot.damp_pos _ (p.index i)

theorem film_bounded : p.film.Bounded (58/100) := fun i => Dot.damp_le _ (p.index i)

theorem symmetric (x : ℝ) : p.paired.film.weight (-x) = p.paired.film.weight x := by
  have he := twin_even A (fun _ => 1) x
  simp only [one_mul] at he
  exact he

end Good

end QXY.Mosaic
