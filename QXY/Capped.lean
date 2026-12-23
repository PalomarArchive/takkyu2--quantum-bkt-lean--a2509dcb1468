module

public import QXY.BoxMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaged tests compatible with all earlier squares in the quotient metric. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n a r : ℕ} {i : Scale} {H : ℝ} {f : Plane → ℝ}

theorem corner_value {x : Plane} {b : ℝ} (h : ∀ y, sep x y ≤ 1 → f y = b) :
    corner f x = b := by
  rw [corner,h x (by rw [sep_self]; omega),h (x-unitH) (by simp [sep,unitH]),
    h (x-unitV) (by simp [sep,unitV]),h (x-unitH-unitV) (by simp [sep,unitH,unitV])]
  ring

theorem corner_quiet {s : Metric n i} (h : Level s f) : Quiet 1 s (corner f) := by
  intro x y hc
  have ht (v) (hv : sep v 0 ≤ 1) : f (x-v) = f (y-v) := by
    have he : sep (-v) 0 ≤ 1 := by simpa [sep] using hv
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact h _ _ (hc _ he).1 (hc _ he).2
  have hp := ht 0 (by rw [sep_self]; omega)
  rw [sub_zero,sub_zero] at hp
  unfold corner
  rw [hp,ht unitH (by decide),ht unitV (by decide),sub_sub,sub_sub,ht (unitH+unitV) (by decide)]

theorem corner_grid (h : Grid r f) (hr : 0 < r) : Grid (4*r) (corner f) := by
  intro x
  obtain ⟨j,hj⟩ := h x
  obtain ⟨k,hk⟩ := h (x-unitH)
  obtain ⟨l,hl⟩ := h (x-unitV)
  obtain ⟨p,hp⟩ := h (x-unitH-unitV)
  refine ⟨j+k+l+p,?_⟩
  rw [corner,hj,hk,hl,hp]
  push_cast
  have : (0:ℝ) < r := by exact_mod_cast hr
  field_simp

theorem corner_lift (h : Lifted n 0 f) : Lifted n 0 (corner f) := by
  intro x v hv
  have he (u : Plane) : f (u+v) = f u := by simpa using h u v hv
  simp only [corner,add_sub_right_comm,he,Int.cast_zero,zero_mul,zero_div,add_zero]

theorem close_proj (c : Site n) (x y : Plane) (h : sep x y ≤ 1) :
    dist c (project n y) ≤ dist c (project n x)+1 :=
  (dist_tri _ _ _).trans (Nat.add_le_add_left ((dist_le rfl rfl).trans h) _)

theorem corner_cone {W : ℕ} (h : Budget i i.r W H) (s : Metric n i) (c : Site n) (k : ℕ) :
    energy (curl n (corner (cone s c i.r W k))) ≤ (3*(k:ℝ)+1)*(4*H^2) := by
  refine (corner_energy (cone_lift s c i.r W k)).trans ?_
  have h₁ := cone_sum h s c k pick (fun x => pick x-unitH-unitV)
    (by simp [sep]) (by simp [sep,unitH,unitV]) (by simp [sep,unitH,unitV])
  have h₂ := cone_sum h s c k (fun x => pick x-unitH) (fun x => pick x-unitV)
    (by simp [sep,unitH]) (by simp [sep,unitV]) (by simp [sep,unitH,unitV])
  linarith

theorem corner_lip {p : ℝ} (hf : ∀ x y, sep x y ≤ 1 → |f x-f y| ≤ p)
    (e : Bond n) : |curl n (corner f) e| ≤ p := by
  have h (v : Plane) := abs_le.mp (hf (left e - v) (right e - v) (by
    simpa [sep] using (dual_ends e).1))
  have h₀ := abs_le.mp (hf _ _ (dual_ends e).1)
  rw [curl_at,corner,corner,sub_sub,sub_sub,abs_le]
  constructor <;> linarith [h unitH,h unitV,h (unitH+unitV)]

theorem corner_test {W k : ℕ} (w : Layer) (hr : w.r = i.r-1) (hi : 1 ≤ i.r)
    (hw : 2 ≤ W) (hh : 1 ≤ H) (h : Budget i i.r W H) (hk : 0 < k)
    (hb : i.D*((stop k i.r W:ℝ)-1)+i.B+1 < w.b)
    (he : (3*(k:ℝ)+1)*(4*H^2) ≤ w.E * (k:ℝ)^2)
    (s : Metric n i) : Tests w n (Quiet 1 s) := by
  intro c
  rw [hr]
  have hp : 0 < 2^k*W := Nat.mul_pos (by positivity) h.pos
  refine normalized s c hk (Nat.mul_pos (by decide) hp)
    (corner_grid (cone_grid s c i.r k h.pos) hp) (corner_lift (cone_lift _ _ _ _ _))
    (corner_quiet (rangeTo_level s c (peak k i.r W))) ?_ ?_
    (corner_lip fun _ _ h' => (cone_lip s c i.r k h.pos h').trans (cone_rate hw hh hk he))
    ((corner_cone h s c k).trans he)
  · intro x hx
    apply corner_value
    intro y hy
    exact cone_top s c k h.pos ((close_proj c x y hy).trans (by omega))
  intro x hx
  apply corner_value
  intro y hy
  have ht := close_proj c y x (by rw [sep_symm]; exact hy)
  have he' : (w.b:ℝ) ≤ dist c (project n y) + (1:ℝ) := by exact_mod_cast hx.trans ht
  exact cone_base s c h.stretch (by linarith) le_rfl

end QXY.Rough
