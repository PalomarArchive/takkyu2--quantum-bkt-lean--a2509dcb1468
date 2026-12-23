module

public import QXY.SparseRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite sum of weighted tests controls general site deficits. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough QXY.Mark

variable {m n : ℕ} {σ τ : State m n} {S : Finset (Site n)}
  {a c p : ℝ} {g : Arc n → ℝ}
  {T : Site n → Type} [∀ x, Fintype (T x)]


def spent (a c : ℝ) (x : Site n) (g : Arc n → ℝ) (b : Bool)
    (σ τ : State m n) (w : List (Arc n)) :=
  readingCost g w + (if b then measuredPair a c σ τ x else 0) - a*cap m^2*overhead g

theorem sum_spent (hs : Sparse S) {U : S → Arc n → ℝ} (h : ∀ x, AtSite x.val (U x))
    {b : S → Bool} {w : List (Arc n)} :
    ∑ x : S, spent a c x.val (U x) (b x) σ τ w =
      tickBill a c (aggregate U) (monitored b) σ τ w := by
  simp only [spent,sum_sub_distrib,sum_add_distrib,← mul_sum,tickBill,sum_mon,sum_read,
    total_ends hs h]

theorem sparse_subset (hs : Sparse S) {V : Finset (Site n)} (hv : V ⊆ S) :
    Sparse V := fun v h₁ h₂ => hs v (hv h₁) (hv h₂)

theorem monitored_sparse (hs : Sparse S) (b : S → Bool) : Sparse (monitored b) := by
  apply sparse_subset hs
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact y.property

structure Tariff (T : Site n → Type) where
  rate : ∀ x, T x → Arc n → ℝ
  useGauge : ∀ x, T x → Bool
  price : ∀ x, T x → ℝ
  atSite : ∀ x t, AtSite x (rate x t)
  opposed : ∀ x t, Opposed (rate x t)
  nn : ∀ x t, 0 ≤ price x t

namespace Tariff

variable (C : Tariff T)

def ledger (σ τ : State m n) (a c : ℝ) (w : List (Arc n)) (x : Site n) :=
  ∑ i, C.price x i * Real.exp (spent a c x (C.rate x i) (C.useGauge x i) σ τ w)

def bill (t : Chooses S T) := ∏ x : S, C.price x.val (t x)
def charge (t : Chooses S T) := aggregate (S:=S) fun x => C.rate x.val (t x)
def labels (t : Chooses S T) := monitored (S:=S) fun x => C.useGauge x.val (t x)

omit [∀ x, Fintype (T x)] in
theorem bill_nn (t : Chooses S T) : 0 ≤ C.bill t := prod_nonneg fun _ _ => C.nn _ _

theorem total (hp : ∀ x, (∑ i, C.price x i) ≤ p) (S : Finset (Site n)) :
    (∑ t : Chooses S T, C.bill t) ≤ p^S.card := by
  rw [show p^S.card = ∏ _ : S, p by simp]
  refine le_trans ?_ (prod_le_prod₀ (f:=fun x : S => ∑ i, C.price x.val i)
    (fun _ _ => sum_nonneg fun _ _ => C.nn _ _) (fun _ _ => hp _))
  exact (Fintype.prod_sum (fun x : S => C.price x.val)).symm.le

theorem expansion (hs : Sparse S) (σ τ : State m n) (a c : ℝ) (w : List (Arc n)) :
    (∏ x ∈ S, C.ledger σ τ a c w x) =
      ∑ t : Chooses S T, C.bill t * Real.exp (tickBill a c (C.charge t) (C.labels t) σ τ w) := by
  rw [← prod_coe_sort S (C.ledger σ τ a c w)]
  unfold ledger
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib,← Real.exp_sum,charge,labels,← sum_spent hs (fun x => C.atSite _ _)]
  rfl

end Tariff

end QXY.Polar
