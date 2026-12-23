module

public import QXY.Curl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Localized, periodic lifts used for one step of the release procedure. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j r b : ℕ} {c : Site n} {f g : Plane → ℝ}

structure Pulse (c : Site n) (r b : ℕ) (f : Plane → ℝ) : Prop where
  pos : 0 < r
  size : b ≤ 17*r
  grid : Grid r f
  zero : Lifted n 0 f
  far : ∀ x, b ≤ dist c (project n x) → f x = 0
  lip : ∀ x y, sep x y ≤ 1 → |f x - f y| ≤ 1/(r:ℝ)

theorem wave_pulse (s : Roads n j) (c : Site n) :
    Pulse c (radius j) (17*radius j) (wave s c) :=
  ⟨radius_pos _,le_rfl,wave_grid s c,wave_lifted s c,fun _ => wave_zero s c,wave_step s c⟩

def spike (c : Site n) (x : Plane) : ℝ := if project n x = c then 1 else 0

theorem spike_pulse (c : Site n) : Pulse c 1 1 (spike c) := by
  refine ⟨by decide,by decide,?_,?_,?_,?_⟩
  · intro x
    by_cases h : project n x = c
    · exact ⟨1,by simp [spike,h]⟩
    exact ⟨0,by simp [spike,h]⟩
  · intro x v hv
    simp [spike,map_add,hv]
  · intro x h
    exact ite_eq_right (fun he => by rw [he,dist_self] at h; omega)
  intro x y _
  unfold spike
  split_ifs <;> norm_num

theorem Pulse.touch (h : Pulse c r b f) {e : Bond n} (he : curl n f e ≠ 0) :
    dist c e.1 ≤ b := by
  obtain ⟨_,h₁,h₂⟩ := dual_ends e
  have h₃ := dist_le (project_pick e.1) (show project n (left e) = _ from rfl)
  have h₄ := dist_le (project_pick e.1) (show project n (right e) = _ from rfl)
  have h₅ := dist_tri c (project n (left e)) e.1
  have h₆ := dist_tri c (project n (right e)) e.1
  rw [dist_symm e.1] at h₃ h₄
  by_contra hno
  apply he
  rw [curl_at,h.far _ (by omega),h.far _ (by omega),sub_zero]

def StillAt (f : Plane → ℝ) (c : Site n) (d : ℕ) :=
  ∀ x, project n x = c → Still f x d

theorem Pulse.disjoint (h : Pulse c r b f) (hg : StillAt g c (b+1)) (e : Bond n) :
    curl n g e = 0 ∨ curl n f e = 0 := by
  by_cases he : curl n f e = 0
  · exact Or.inr he
  have hd := h.touch he
  obtain ⟨v,hv,ha⟩ := dist_lift (pick e.1) c
  rw [project_pick,dist_symm,sep_symm] at ha
  obtain ⟨_,h₁,h₂⟩ := dual_ends e
  have hl := sep_tri v (pick e.1) (left e)
  have hr := sep_tri v (pick e.1) (right e)
  exact Or.inl (sub_eq_zero.mpr ((hg v hv _ (by omega : sep v (left e) ≤ b+1)).trans
    (hg v hv _ (by omega : sep v (right e) ≤ b+1)).symm))

theorem energy_cost {I : Type} [Fintype I] (x : I → ℝ) {s : Finset I}
    (hs : ∀ i, x i ≠ 0 → i ∈ s) {a : ℝ} (ha : ∀ i, |x i| ≤ a) :
    energy x ≤ s.card * a^2 := by
  rw [energy,← sum_subset (subset_univ s) (fun i _ hi => by
    simp [not_ne_iff.mp (mt (hs i) hi)])]
  refine (sum_le_sum (g := fun _ => a^2) fun i _ => ?_).trans_eq (by simp)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha i) _

theorem Pulse.energy_le (h : Pulse c r b f) : energy (curl n f) ≤ 200000 := by
  let s := disk c b ×ˢ (univ : Finset Bool)
  refine (energy_cost _ (s := s) (fun e he => mem_product.mpr
    ⟨mem_disk.mpr (h.touch he),mem_univ _⟩) (fun e => h.lip _ _ (dual_ends e).1)).trans ?_
  have h₁ := h.pos
  have h₂ := h.size
  have hs : s.card ≤ 200000*r^2 := by
    rw [card_product,card_univ,Fintype.card_bool]
    have hl : 2*b+1 ≤ 35*r := by omega
    have hk := (disk_card c b).trans (Nat.pow_le_pow_left hl 2)
    nlinarith
  have hr : 0 < (r:ℝ) := by exact_mod_cast h₁
  field_simp
  rw [mul_comm]
  exact_mod_cast hs

theorem ramp_energy (s : Roads n j) : energy (curl n (ramp s)) ≤ 200000 := by
  refine (energy_cost _ (s := univ) (fun _ _ => mem_univ _)
    (fun e => ramp_step s _ _ (dual_ends e).1)).trans ?_
  rw [card_univ,card_bond]
  have hn : (0:ℝ) < side n := by unfold side; positivity
  push_cast
  field_simp
  norm_num

end QXY.Ray
