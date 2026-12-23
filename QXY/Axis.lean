module

public import QXY.ShellHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reflect a shell witness, then correct the axial distance by at most two. -/

@[expose] public section
noncomputable section

open Classical

namespace QXY

variable {n m d k : ℕ} {c J β : ℝ}

def linkCost (m : ℕ) := 4*cap m^2
theorem link_pos (m : ℕ) : 0 < linkCost m := by unfold linkCost; have := cap_pos m; positivity

def pointX (n d : ℕ) : Site n := ((d : Coord n),0)

theorem pointX_add (n u v : ℕ) : pointX n (u+v) = pointX n u + pointX n v := by
  simp [pointX]

theorem pointX_step (n u : ℕ) : pointX n u = u • step false := by
  simp [pointX,step,Prod.smul_mk,nsmul_eq_mul]

theorem two_apart (hc : 0 < c) (m n u v : ℕ) (h : u ≤ v+2) (h' : v ≤ u+2) :
    localFloor m c ≤ equalCorr m c (pointX n u) (pointX n v) := by
  have he (a b : ℕ) (ha : a ≤ b) (hb : b ≤ a+2) :
      localFloor m c ≤ equalCorr m c (pointX n a) (pointX n b) := by
    have hh := short_floor hc m (pointX n a) false (b-a) (by omega)
    rwa [← pointX_step,← pointX_add,Nat.add_sub_of_le ha] at hh
  rcases le_total u v with hu|hu
  · exact he u v hu h'
  exact (he v u hu h).trans_eq (corr_symm m c 0 _ _)

theorem link_equal {x y z : Site n} {A B : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : A ≤ equalCorr m c x y) (hy : B ≤ equalCorr m c y z) :
    A * B / linkCost m ≤ equalCorr m c x z := by
  rw [div_le_iff₀ (link_pos _),mul_comm _ (linkCost _)]
  exact (mul_le_mul hx hy hb (ha.trans hx)).trans (join_equal hc m x y z)

theorem reflect_link {A : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ A) (y : Coord n)
    (h : A ≤ equalCorr m c 0 ((k:Coord n),y)) :
    A^2 / linkCost m ≤ equalCorr m c 0 (pointX n (2*k)) := by
  rw [sq]
  refine link_equal hc ha ha h ?_
  rw [equal_difference m c _ (pointX n (2*k)),show pointX n (2*k) - ((k:Coord n),y) =
    ((k:Coord n),-y) by simp [pointX,two_mul],← equal_reflect]
  exact h

def axisFloor (m : ℕ) (c : ℝ) := min (localFloor m c)
  (shellPrefactor (shellCost m c)^2 * localFloor m c / linkCost m ^ 2)

theorem axisFloor_pos (hc : 0 < c) (m : ℕ) : 0 < axisFloor m c := by
  have := localFloor_pos hc m
  have := shellPrefactor_pos (shell_pos m c)
  have := link_pos m
  unfold axisFloor
  positivity

theorem axis_lower (hc : 0 < β*J) (hu : 2/25 ≤ U m n J β false)
    (hd : 2*d ≤ side n) :
    axisFloor m (β*J) / (1+(d:ℝ))^4 ≤ equalCorr m (β*J) 0 (pointX n d) := by
  by_cases hs : d ≤ 2
  · have h := two_apart hc m n 0 d (by omega) (by omega)
    rw [show pointX n 0 = 0 by simp [pointX]] at h
    refine (div_le_self (axisFloor_pos hc _).le (one_le_pow₀ (by simp))).trans ?_
    exact (min_le_left ..).trans h
  let k := d/2
  obtain ⟨u,hu₁,hu₂,y,h⟩ := oriented_hit hc.le hu (show k+1 ≤ across n by unfold k across; omega)
  have ha := shellPrefactor_pos (shell_pos m (β*J))
  have hp := localFloor_pos hc m
  have hl := link_pos m
  have hb := reflect_link hc.le (div_nonneg ha.le (sq_nonneg _)) y h.le
  have hu₃ := two_apart hc m n (2*u) d (by unfold k at *; omega) (by unfold k at *; omega)
  refine le_trans ?_ (link_equal hc.le (div_nonneg (sq_nonneg _) hl.le) hp.le hb hu₃)
  have hk : (k:ℝ)+1 ≤ 1+(d:ℝ) := by
    rw [add_comm (1:ℝ)]
    exact_mod_cast (show k+1 ≤ d+1 by unfold k; omega)
  unfold axisFloor
  refine (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hk 4)).trans ?_
  apply le_of_eq
  field_simp

end QXY
