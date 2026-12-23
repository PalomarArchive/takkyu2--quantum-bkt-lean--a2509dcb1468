module

public import QXY.LongRow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translations, reversal and reflection for currents and their correcting heights. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n : ℕ} {P Q : Stream n} {f g : Surface n} {x y z : Site n} {u t : ℝ}

def flip (v : Stream n) : Stream n := fun e => v (e.1.swap,!e.2)
def flipH (f : Surface n) : Surface n := fun x => -f x.swap

@[simp] theorem flip_flip (v : Stream n) : flip (flip v) = v := by
  funext e
  simp [flip]

theorem flip_source (P : Stream n) (x : Site n) : source x (flip P) = source x.swap P := by
  rcases x with ⟨x,y⟩
  simp [source,flip,step]
  ring

theorem flip_rot (f : Surface n) : flip (rot n f) = rot n (flipH f) := by
  funext e
  rcases e with ⟨⟨x,y⟩,i⟩
  cases i <;> simp [flip,rot_at,flipH,step] <;> ring

theorem flip_energy (v : Stream n) : Ray.energy (flip v) = Ray.energy v := by
  let E : Bond n ≃ Bond n :=
    ⟨fun e => (e.1.swap,!e.2), fun e => (e.1.swap,!e.2), by simp [Function.LeftInverse],
      by simp [Function.RightInverse,Function.LeftInverse]⟩
  exact Equiv.sum_comp E (fun e => v e ^ 2)

def slide (z : Site n) (v : Stream n) : Stream n := fun e => v (e.1-z,e.2)
def slideH (z : Site n) (f : Surface n) : Surface n := fun x => f (x-z)

theorem slide_source (P : Stream n) (x z : Site n) :
    source x (slide z P) = source (x-z) P := by
  simp only [source,LinearMap.coe_mk,AddHom.coe_mk,slide]
  rw [sub_right_comm x (step false),sub_right_comm x (step true)]

theorem slide_rot (z : Site n) (f : Surface n) : slide z (rot n f) = rot n (slideH z f) := by
  funext e
  rcases e with ⟨x,i⟩
  cases i <;> simp [slide,rot_at,slideH,sub_right_comm x z]

theorem slide_energy (z : Site n) (v : Stream n) : Ray.energy (slide z v) = Ray.energy v :=
  Equiv.sum_comp ((Equiv.subRight z).prodCongr (Equiv.refl Bool)) (fun e => v e ^ 2)

def Route (x y : Site n) (u : ℝ) : Prop :=
  ∃ (P : Stream n) (f : Surface n), IntegerFlow P ∧
    (∀ w, source w P = unitAt x w - unitAt y w) ∧ Ray.energy (P + rot n f) ≤ u

theorem Route.reverse (h : Route x y u) : Route y x u := by
  obtain ⟨P,f,hp,hs,he⟩ := h
  refine ⟨-P,-f,?_,fun w => ?_,?_⟩
  · intro e
    obtain ⟨k,hk⟩ := hp e
    exact ⟨-k,by simp [hk]⟩
  · rw [map_neg,hs,neg_sub]
  rwa [map_neg,← neg_add,Ray.energy,show (∑ i, (-(P+rot n f)) i ^ 2) =
    Ray.energy (P+rot n f) by simp only [Ray.energy,Pi.neg_apply,neg_sq]]

theorem Route.translate (h : Route x y u) (z : Site n) : Route (x+z) (y+z) u := by
  obtain ⟨P,f,hp,hs,he⟩ := h
  refine ⟨slide z P,slideH z f,fun e => hp _,fun w => ?_,?_⟩
  · rw [slide_source,hs]
    simp only [unitAt,sub_eq_iff_eq_add]
  rw [← slide_rot]
  exact (slide_energy z (P + rot n f)).le.trans he

theorem Route.reflect (h : Route x y u) : Route x.swap y.swap u := by
  obtain ⟨P,f,hp,hs,he⟩ := h
  refine ⟨flip P,flipH f,fun e => hp _,fun w => ?_,?_⟩
  · rw [flip_source,hs]
    simp only [unitAt,Prod.swap_eq_iff_eq_swap]
  rw [← flip_rot]
  exact (flip_energy (P + rot n f)).le.trans he

theorem Route.join (h : Route x y u) (k : Route y z t) : Route x z (2*u+2*t) := by
  obtain ⟨P,f,hp,hs,he⟩ := h
  obtain ⟨Q,g,hq,hr,hv⟩ := k
  refine ⟨P+Q,f+g,?_,fun w => ?_,?_⟩
  · intro e
    obtain ⟨a,ha⟩ := hp e
    obtain ⟨b,hb⟩ := hq e
    exact ⟨a+b,by simp [ha,hb]⟩
  · rw [map_add,hs,hr]
    ring
  rw [map_add,add_add_add_comm]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)))
  rw [Ray.energy,Ray.energy,Ray.energy,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [Pi.add_apply]
  nlinarith [sq_nonneg ((P+rot n f) e - (Q+rot n g) e)]

end QXY.Dipole
