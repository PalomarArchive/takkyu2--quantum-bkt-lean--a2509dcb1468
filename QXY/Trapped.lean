module

public import QXY.Burden
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inhomogeneous quadratic wells and deletion of an individual site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {m n ν : ℕ} {G : Op m n} {b r : ℝ} {u : Site n → ℝ}

def pinning (m ν : ℕ) (u : Site n → ℝ) (S : Finset (Site n)) :=
  ∑ x ∈ S, (-(u x)) • well m ν x

theorem pin_symm (m ν : ℕ) (u : Site n → ℝ) (S : Finset (Site n)) :
    (pinning m ν u S).IsSymm := by
  rw [IsSymm,pinning,transpose_sum]
  simp only [transpose_smul,well_t]

theorem pin_metz (m ν : ℕ) (u : Site n → ℝ) (S : Finset (Site n)) :
    Metz (pinning m ν u S) := by
  intro σ τ h
  simp only [pinning,Matrix.sum_apply,Matrix.smul_apply,well,diagonal_apply_ne _ h,
    smul_zero,sum_const_zero,le_refl]

theorem trap_symm (ν : ℕ) (u : Site n → ℝ) (hs : G.IsSymm) :
    (pinning m ν u univ + G).IsSymm := (pin_symm ..).add hs

theorem trap_metz (ν : ℕ) (u : Site n → ℝ) (hs : PositiveEntries G) :
    Metz (pinning m ν u univ + G) :=
  fun i j h => add_nonneg (pin_metz m ν u univ i j h) (hs i j)

def box (ν : ℕ) (u : Site n → ℝ) (G : Op m n) := pinning m ν u univ + G

variable {t : ℝ}

theorem bounded_well (h : ν ≤ m+1) (hm : Motion G b) (x : Site n) (hu : 0 ≤ u x)
    (ht : Pop (box ν u G) t) : u x/2 * avg (box ν u G) (well m ν x) ≤ 3 + b*t := by
  obtain ⟨F,R,hg,hf,hs,hp,hr,hh⟩ := hm.site x
  let X := univ \ ({x} : Finset (Site n))
  have hA := trap_metz ν u hm.pos
  have hS := trap_symm ν u hm.symm
  have he : box ν u G = (pinning m ν u X + F) + (-u x) • well m ν x + R := by
    rw [box,hg,pinning,pinning,sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ x)]
    unfold X
    abel
  have hf' : pinning m ν u X + F ∈ supportSpace (· ≠ x) (Digit m) ℝ := by
    refine Submodule.add_mem _ (Submodule.sum_mem _ (fun y hy => Submodule.smul_mem _ _
      (well_supported m ν ?_))) hf
    exact fun hx => (mem_sdiff.mp hy).2 (mem_singleton.mpr hx)
  have hm' : Metz (pinning m ν u X + F) :=
    fun i j e => add_nonneg (pin_metz _ _ _ _ i j e) (hp i j)
  exact (half_local h hu hA hS hr hf' hm' ((pin_symm ..).add hs) he).trans
    (add_le_add le_rfl (hh _ _ hS hA ht))

end QXY.Bose
