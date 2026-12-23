module

public import QXY.Trapped
public import QXY.BoseTraffic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A simultaneous population bound uniform in both the volume and the occupation ceiling. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {m n ν : ℕ} {β t : ℝ} {u : Site n → ℝ} {G : Op m n}

theorem population_arith (hb : 0 < β)
    (h : β/4*(2*scale ν β*(t-ν)-scale ν β^2) ≤ 3 + 1000000*β*t) :
    t ≤ 16*scale ν β := by
  let D := scale ν β
  have he : 100000000 + (ν:ℝ) ≤ D := scale_ge ..
  have hd : 0 < D := scale_pos ..
  have hs : 1 ≤ β*D^2 := scale_sq ν hb
  by_contra! ht
  change 16*D < t at ht
  have h₁ : 2*D*(t-ν)-D^2 ≥ 2*D*t-3*D^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (ν:ℝ) ≤ D by linarith) hd.le]
  have h₂ : 12 ≤ 12*β*D^2 := by nlinarith
  have h₃ : 1000000*t ≤ D*t/4 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (4000000:ℝ) ≤ D by linarith)
      (show 0 ≤ t by linarith)]
  change β/4*(2*D*(t-ν)-D^2) ≤ 3 + 1000000*β*t at h
  have hu : 16*D^2 < D*t := by nlinarith [mul_lt_mul_of_pos_left ht hd]
  linarith [mul_le_mul_of_nonneg_left h₁ hb.le, mul_le_mul_of_nonneg_left h₃ hb.le,
    mul_lt_mul_of_pos_left hu hb]

structure Confined (m ν : ℕ) (β : ℝ) (u : Site n → ℝ) (G : Op m n) : Prop where
  ceiling : ν ≤ m+1
  positive : 0 < β
  conf : ∀ x, β/2 ≤ u x
  hops : Motion G (1000000*β)

namespace Confined

theorem metz (h : Confined m ν β u G) : Metz (box ν u G) := trap_metz ν u h.hops.pos

theorem symm (h : Confined m ν β u G) : (box ν u G).IsSymm := trap_symm ν u h.hops.symm

theorem energy (h : Confined m ν β u G) (ht : Pop (box ν u G) t) (x : Site n) :
    β/4 * avg (box ν u G) (well m ν x) ≤ 3 + 1000000*β*t := by
  have hb := h.positive
  have hu := h.conf x
  exact (mul_le_mul_of_nonneg_right (show β/4 ≤ u x/2 by linarith)
    (avg_nn h.metz (well_nn m ν x))).trans (bounded_well h.ceiling h.hops x (by linarith) ht)

theorem population (h : Confined m ν β u G) : Pop (box ν u G) (16*scale ν β) := by
  obtain ⟨x,_,hx⟩ := univ.exists_max_image
    (fun y => avg (box ν u G) (move m y y)) univ_nonempty
  have hp : Pop (box ν u G) (avg (box ν u G) (move m x x)) := fun y => hx y (mem_univ _)
  have hb := h.positive
  intro y
  exact (hp y).trans (population_arith hb ((mul_le_mul_of_nonneg_left
    (mean_bound h.metz ν x (scale ν β)) (by positivity : 0 ≤ β/4)).trans (h.energy hp x)))

theorem off (h : Confined m ν β u G) (x y : Site n) :
    avg (box ν u G) (move m x y) ≤ 16*scale ν β :=
  h.population.off h.symm h.metz x y

theorem pin_low (h : Confined m ν β u G) (hν : 100000001 ≤ ν) (hb : 1 ≤ β)
    (x : Site n) : avg (box ν u G) (well m ν x) ≤ 200000000 * ν := by
  have he := h.energy h.population x
  apply le_of_mul_le_mul_left _ (show 0 < β/4 by linarith)
  have ht : (1:ℝ) ≤ ν := by exact_mod_cast (show 1 ≤ ν by omega)
  have hu := one_le_mul_of_one_le_of_one_le hb ht
  linarith [mul_le_mul_of_nonneg_left (scale_hi hν hb) h.positive.le]

end Confined

end QXY.Bose
