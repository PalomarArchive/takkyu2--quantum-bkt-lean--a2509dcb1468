module

public import QXY.SquareBid
public import QXY.TailRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometry and energy invariants for arbitrarily large ratios. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {R b : ℕ} {i j : Label n}
variable {M : Ground n} {U V : Device} {E K : ℝ} {t : Chance} {P : Finset (Site n) → ℝ}
variable {G : Rules}
variable {a u a' u' w g E' K' : ℝ} {H : ℕ} {C : Ground n → Prop}
variable {Z q L : ℝ} {p : ℕ} {v : ℕ → ℝ} {l : ℕ}

def slow (s : ℝ) := 1+1/s
def ceiling (s : ℝ) := 31/10-100/s

theorem late_timing (hs : 4096 ≤ p) (hD : 0 < D) (ht : D ≤ 2*r) :
    Timing (2*((p+1)*r)) 0 (p*r) r ((p+2)*r) D ((p+2)*r) := by
  have he : 2*r ≤ p*r := Nat.mul_le_mul_right r (by omega)
  simp only [add_mul,one_mul]
  constructor
  · constructor <;> omega
  all_goals omega

theorem ratio_reserve {x y : ℝ} (hs : 4096 ≤ x) (hr : 5 ≤ y) :
    (2*y+1)^3 ≤ reserve (slow x)*(2*(x*y)+1)^3 := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have he : reserve (slow x) = 1/(2*x+1)^2 := by
    have ht : 0 < 1+(1+1/x) := by positivity
    rw [reserve,slow,show (1-(1+1/x))/(1+(1+1/x)) = -1/(2*x+1) by field_simp; ring,div_pow]
    norm_num
  rw [he]
  refine le_trans (b:=(3*y)^3) (by gcongr; linarith) ?_
  refine le_trans (b:=1/(2*x+1)^2*(2*(x*y))^3) ?_ (by gcongr; linarith)
  field_simp
  obtain ⟨b,hb,rfl⟩ := exists_nonneg_add_of_le hs
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem late_cap (hr : 5 ≤ r) (hp : 4096 ≤ p) :
    Cap r (p*r) (slow p) := by
  have he : 2*r ≤ p*r := Nat.mul_le_mul_right r (by omega)
  have hs : (4096:ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨by omega,by omega,by unfold slow; exact le_add_of_nonneg_right (by positivity),?_⟩
  rw [onset,ite_eq_right (by omega : r ≠ 1),ite_eq_left (And.intro hr he),Nat.cast_mul]
  refine le_trans ?_ (ratio_reserve hs (by exact_mod_cast hr))
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

theorem ceiling_cost {s : ℝ} (hs : 4096 ≤ s) :
    ceiling s * slow s ^ 2 ≤ ceiling (2*s) := by
  have hp : 0 < s := by linarith
  unfold ceiling slow
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem late_energy (hp : 4096 ≤ p) (he : E ≤ ceiling p) :
    E*slow p ^ 2 ≤ ceiling ↑(2*p:ℕ) := by
  push_cast
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
    (ceiling_cost (by exact_mod_cast hp))

theorem late_slope (hp : 4096 ≤ p) (hk : K ≤ (r:ℝ)/2) :
    K*(1+2*slow p) ≤ (↑((p+2)*r:ℕ):ℝ)/2 := by
  have ha : (4096:ℝ) ≤ p := by exact_mod_cast hp
  have hh : (0:ℝ) < p := by linarith
  have ht : 1+2*slow p ≤ (p:ℝ)+2 := by
    have he : 1/(p:ℝ) ≤ 1 := (div_le_self (by norm_num) (by linarith))
    unfold slow
    linarith
  refine (mul_le_mul hk ht (by unfold slow; positivity) (by positivity)).trans_eq ?_
  push_cast
  ring

end QXY.Cluster
