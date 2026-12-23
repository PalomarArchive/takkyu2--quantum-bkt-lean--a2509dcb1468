module

public import QXY.DensityBound
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A volume-independent accounting of the hopping terms incident to any one site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {m n : ℕ} {G H : Op m n} {a b : ℝ}

structure Motion (G : Op m n) (a : ℝ) : Prop where
  pos : PositiveEntries G
  symm : G.IsSymm
  site : ∀ x : Site n, ∃ F R : Op m n, G = F+R ∧
    F ∈ supportSpace (· ≠ x) (Digit m) ℝ ∧ F.IsSymm ∧
    PositiveEntries F ∧ PositiveEntries R ∧
    ∀ (A : Op m n) (t : ℝ), A.IsSymm → Metz A → Pop A t → avg A R ≤ a*t

theorem Motion.weaken (h : Motion G a) (he : a ≤ b) : Motion G b := by
  refine ⟨h.pos,h.symm,fun x => ?_⟩
  obtain ⟨F,R,hg,hf,hs,hp,hr,hu⟩ := h.site x
  exact ⟨F,R,hg,hf,hs,hp,hr,fun A t ha hm ht =>
    (hu A t ha hm ht).trans (mul_le_mul_of_nonneg_right he (ht.nonneg hm))⟩

theorem Motion.add (h : Motion G a) (k : Motion H b) : Motion (G+H) (a+b) := by
  refine ⟨h.pos.add k.pos,h.symm.add k.symm,fun x => ?_⟩
  obtain ⟨F,R,hg,hf,hs,hp,hr,hu⟩ := h.site x
  obtain ⟨U,V,hv,hq,ht,hw,hk,hl⟩ := k.site x
  refine ⟨F+U,R+V,by rw [hg,hv]; abel,Submodule.add_mem _ hf hq,hs.add ht,hp.add hw,
    hr.add hk,fun A t ha hm h' => ?_⟩
  rw [map_add,add_mul]
  exact add_le_add (hu A t ha hm h') (hl A t ha hm h')

def bridgeHop (m : ℕ) (x y : Site n) := symmPart (move m x y)

theorem bridge_eq (m : ℕ) (x y : Site n) :
    bridgeHop m x y = (1/2:ℝ) • move m x y + (1/2:ℝ) • move m y x := by
  rw [bridgeHop,symmPart,move_t]

theorem bridge_pos (m : ℕ) (x y : Site n) : PositiveEntries (bridgeHop m x y) := by
  rw [bridge_eq]
  exact ((move_nn _ _ _).smul (by norm_num)).add ((move_nn _ _ _).smul (by norm_num))

theorem bridge_symm (m : ℕ) (x y : Site n) : (bridgeHop m x y).IsSymm := by
  rw [IsSymm,bridge_eq,transpose_add,transpose_smul,transpose_smul,move_t,move_t,add_comm]

theorem bridge_off {A : Op m n} {t : ℝ} (hs : A.IsSymm) (ha : Metz A) (ht : Pop A t)
    (x y : Site n) : avg A (bridgeHop m x y) ≤ t := by
  rw [bridge_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith [ht.off hs ha x y,ht.off hs ha y x]

theorem bridge_motion (m : ℕ) (x y : Site n) (ha : 0 ≤ a) : Motion (a • bridgeHop m x y) a := by
  have hp := (bridge_pos m x y).smul ha
  refine ⟨hp,(bridge_symm m x y).smul _,fun _ =>
    ⟨0,_,(zero_add _).symm,Submodule.zero_mem _,Matrix.isSymm_zero,fun _ _ => le_rfl,
      hp,fun A t hs hm ht => ?_⟩⟩
  rw [map_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (bridge_off hs hm ht x y) ha

theorem zero_motion (m n : ℕ) : Motion (0 : Op m n) 0 := by
  simpa only [zero_smul] using bridge_motion m (0:Site n) 0 (le_refl (0:ℝ))

end QXY.Bose
