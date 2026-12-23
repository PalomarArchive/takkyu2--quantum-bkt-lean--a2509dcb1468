module

public import Mathlib

/-!
# Zero-field quantum XY and grand-canonical Bose–Hubbard models
The side is `n + 4`, twice the spin is `m + 1`. Both indices range over ℕ.
False and true label the horizontal and vertical axes, respectively.
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped Matrix

namespace QXY

def spin (m : ℕ) : ℝ := (m + 1 : ℝ) / 2
abbrev side (n : ℕ) := n + 4
abbrev Coord (n : ℕ) := ZMod (side n)
abbrev Site (n : ℕ) := Coord n × Coord n
abbrev Bond (n : ℕ) := Site n × Bool
abbrev Arc (n : ℕ) := Bond n × Bool
abbrev State (m n : ℕ) := Site n → Fin (m + 2)
abbrev Op (m n : ℕ) := Matrix (State m n) (State m n) ℝ
abbrev COp (m n : ℕ) := Matrix (State m n) (State m n) ℂ

variable {n : ℕ}

def coord (i : Bool) (x : Site n) : Coord n := if i then x.2 else x.1
def step (i : Bool) : Site n := if i then (0, 1) else (1, 0)
def tip (e : Bond n) : Site n := e.1 + step e.2
def src (a : Arc n) : Site n := if a.2 then tip a.1 else a.1.1
def dst (a : Arc n) : Site n := if a.2 then a.1.1 else tip a.1
def cross (i : Bool) (a : Arc n) : ℤ :=
  if a.1.2 = i ∧ (coord i a.1.1).val + 1 = side n then
    if a.2 then -1 else 1
  else 0
def rad (z : Coord n) : ℕ := min z.val (side n - z.val)
def R (x : Site n) : ℕ := max (rad x.1) (rad x.2)
def raise (m : ℕ) (x : Site n) : Op m n := Matrix.of fun σ τ =>
  if (σ x).val = (τ x).val + 1 ∧ ∀ y, y ≠ x → σ y = τ y
  then Real.sqrt (((τ x).val + 1 : ℝ) * ((m : ℝ) + 1 - (τ x).val))
  else 0
def lower (m : ℕ) (x : Site n) : Op m n := (raise m x)ᵀ
def pair (m : ℕ) (x y : Site n) : Op m n := raise m x * lower m y
def hop (m : ℕ) (a : Arc n) : Op m n := pair m (dst a) (src a)
def H (m n : ℕ) (J : ℝ) : Op m n := (-J) • ∑ a : Arc n, hop m a
def heat (m n : ℕ) (J β : ℝ) := NormedSpace.exp ((-β) • H m n J)
def Z (m n : ℕ) (J β : ℝ) := (heat m n J β).trace
def G (m : ℕ) (J β : ℝ) (x : Site n) : ℝ :=
  (heat m n J β * pair m 0 x).trace / Z m n J β

def twistedH (m n : ℕ) (J : ℝ) (i : Bool) (θ : ℝ) : COp m n :=
  (-(J : ℂ)) • ∑ a : Arc n, Complex.exp (θ * (cross i a : ℂ) * Complex.I) •
    (hop m a).map Complex.ofReal

def twistedZ (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) : ℝ :=
  (NormedSpace.exp ((-(β : ℂ)) • twistedH m n J i θ)).trace.re
def D (m n : ℕ) (J β : ℝ) (i : Bool) : ℝ :=
  1 - twistedZ m n J β i (Real.pi / 2) / Z m n J β

/-- Dimensionless helicity modulus for the total angle across one seam. -/
def U (m n : ℕ) (J β : ℝ) (i : Bool) : ℝ :=
  -deriv (deriv fun θ => Real.log (twistedZ m n J β i θ)) 0
def average (m n : ℕ) (J β : ℝ) : ℝ :=
  (∑ x : Site n, G m J β x) / (side n : ℝ)^2
def vertical (m : ℕ) (x : Site n) : Op m n :=
  Matrix.diagonal (fun σ : State m n => ((σ x).val : ℝ) - spin m)

def isThreshold (a : ℝ) : Prop :=
  7/40 < a ∧ a < 9/50 ∧ (2*(1-a)^2-1)^2 = a*(1-a)^2
def alpha : ℝ := sInf {a | isThreshold a}
def boxRate (m : ℕ) (J β : ℝ) (i : Bool) (k : ℕ) : ℝ :=
  Real.log (alpha / D m (2*k) J β i) / side (2*k)

def mass (m : ℕ) (J β : ℝ) (i : Bool) : ℝ :=
  sSup (Set.range (boxRate m J β i))
def rateLimit (f : ℕ → ℝ) (μ : ℝ) : Prop :=
  Tendsto (fun k => -Real.log (f (2*k)) / side (2*k)) atTop (𝓝 μ)

def exponential (m : ℕ) (J β : ℝ) (i : Bool) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∀ x : Site n, G m J β x ≤ C * Real.exp (-r * R x)) ∧
    U m n J β i ≤ C * (side n : ℝ)^2 * Real.exp (-r * side n)

def algebraic (m : ℕ) (J β : ℝ) (i : Bool) : Prop :=
  ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
    (∀ n : ℕ, 2/25 ≤ U m n J β i ∧ ∀ x : Site n,
      c / (1 + (R x : ℝ))^8 ≤ G m J β x ∧ G m J β x ≤ C * (1 + (R x : ℝ))^(-η)) ∧
    Tendsto (fun n => average m n J β) atTop (𝓝 0)

def massivePhase (m : ℕ) (J β : ℝ) (i : Bool) : Prop :=
  0 < mass m J β i ∧ (∀ r, 0 < r → r < mass m J β i → exponential m J β i r) ∧
    Tendsto (fun n => U m n J β i) atTop (𝓝 0)
def criticalPhase (m : ℕ) (J β : ℝ) (i : Bool) : Prop :=
  mass m J β i = 0 ∧ algebraic m J β i

def transition (m : ℕ) (J : ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ u ≤ v ∧
    (∀ β, 0 < β → β < u → ∀ i, massivePhase m J β i) ∧
    (∀ i, criticalPhase m J u i) ∧
    (∀ β ≥ v, ∀ i, criticalPhase m J β i) ∧
    (∀ s < v, ∃ β, 0 < β ∧ s < β ∧ β < v ∧ ∀ i, massivePhase m J β i)

def ModelFaithfulness : Prop :=
  (∀ m : ℕ, 0 < spin m ∧ 2 * spin m = (m : ℝ) + 1) ∧
  ∀ m n : ℕ, Nonempty (State m n) ∧ Fintype.card (Site n) = side n ^ 2 ∧
    Fintype.card (Bond n) = 2 * side n ^ 2 ∧ Fintype.card (State m n) = (m+2)^(side n ^ 2) ∧
    (∀ e : Bond n, tip e ≠ e.1) ∧
    (∀ e f : Bond n, e.1 = f.1 → tip e = tip f → e = f) ∧
    (∀ e f : Bond n, e.1 = tip f → tip e ≠ f.1) ∧
    (∀ x y : Site n, x ≠ y → lower m x * raise m y = raise m y * lower m x) ∧
    (∀ x : Site n,
      vertical m x * raise m x - raise m x * vertical m x = raise m x ∧
      raise m x * lower m x - lower m x * raise m x = (2:ℝ) • vertical m x ∧
      (vertical m x)^2 + (1/2:ℝ) • (raise m x * lower m x + lower m x * raise m x) =
        (spin m * (spin m + 1)) • (1 : Op m n)) ∧
    ∀ J : ℝ, 0 < J → (H m n J).IsSymm ∧ H m n J ≠ 0 ∧
      H m n J = (-J) • ∑ e : Bond n, (pair m (tip e) e.1 + pair m e.1 (tip e))

section
local instance realAction : ContinuousSMul ℝ ℝ := ⟨continuous_mul⟩

def ThermalResponse : Prop :=
  ∀ (m n : ℕ) (J β : ℝ), 0 < J → 0 < β → ∀ i : Bool,
    0 < Z m n J β ∧ ((m:ℝ)+2)^(side n^2) ≤ Z m n J β ∧
    (∀ x : Site n, 0 < G m J β x) ∧
    (∀ θ, (twistedH m n J i θ).IsHermitian ∧
      (twistedZ m n J β i θ : ℂ) = (NormedSpace.exp ((-(β:ℂ)) • twistedH m n J i θ)).trace ∧
      0 < twistedZ m n J β i θ ∧ twistedZ m n J β i θ ≤ Z m n J β ∧
      twistedZ m n J β i (-θ) = twistedZ m n J β i θ) ∧
    twistedZ m n J β i 0 = Z m n J β ∧ Function.Periodic (twistedZ m n J β i) (2*Real.pi) ∧
    Differentiable ℝ (fun θ => Real.log (twistedZ m n J β i θ)) ∧
    HasDerivAt (fun θ => Real.log (twistedZ m n J β i θ)) 0 0 ∧
    HasDerivAt (deriv fun θ => Real.log (twistedZ m n J β i θ)) (-U m n J β i) 0 ∧
    0 < D m n J β i ∧ D m n J β i < 1 ∧ D m n J β i ≤ U m n J β i

end

def MassCriterion : Prop :=
  isThreshold alpha ∧ (∀ a, isThreshold a → a = alpha) ∧
  ∀ (m : ℕ) (J β : ℝ), 0 < J → 0 < β → ∀ i : Bool,
    0 ≤ mass m J β i ∧ (∀ j, mass m J β i = mass m J β j) ∧
    BddAbove (Set.range (boxRate m J β i)) ∧
    (∀ r, r < mass m J β i ↔ ∃ k, D m (2*k) J β i < alpha * Real.exp (-r * side (2*k))) ∧
    (mass m J β i = 0 ↔ ∀ k, alpha ≤ D m (2*k) J β i) ∧
    IsOpen {t | 0 < t ∧ 0 < mass m J t i} ∧
    rateLimit (fun n => D m n J β i) (mass m J β i) ∧
    rateLimit (fun n => U m n J β i) (mass m J β i)

def AllSpinDichotomy : Prop :=
  ∀ (m : ℕ) (J β : ℝ), 0 < J → 0 < β → ∀ i : Bool,
    (massivePhase m J β i ∨ criticalPhase m J β i) ∧
    ¬ (massivePhase m J β i ∧ criticalPhase m J β i) ∧
    (massivePhase m J β i ↔ ∃ k, D m (2*k) J β i < alpha) ∧
    (massivePhase m J β i ↔ Tendsto (fun n => U m n J β i) atTop (𝓝 0)) ∧
    (massivePhase m J β i ↔ ∃ r, 0 < r ∧ exponential m J β i r) ∧
    (criticalPhase m J β i ↔ algebraic m J β i) ∧
    (criticalPhase m J β i → (∀ k, alpha ≤ U m (2*k) J β i) ∧ (∀ n, 2/25 < U m n J β i))

def PowerLaw : Prop :=
  ∀ (m : ℕ) (J β : ℝ), 0 < J → 0 < β →
    (∀ (n : ℕ) (x : Site n), G m J β x ≤ (spin m + 1/2)^2 *
      (1 + ((rad x.1 + rad x.2 : ℕ) : ℝ)) ^ (-(1/(128*(1+β*J*(spin m + 1/2)^2)) : ℝ))) ∧
    Tendsto (fun n => average m n J β) atTop (𝓝 0)

def HotRegion : Prop :=
  ∀ (m : ℕ) (J β : ℝ), 0 < J → 0 < β → β * J * (spin m + 1/2)^2 ≤ 1/32 →
    (∀ i, massivePhase m J β i) ∧ ∀ n : ℕ,
      (∀ x : Site n, G m J β x ≤ 2*(spin m + 1/2)^2 * (1/2:ℝ)^R x) ∧
      (∀ i, U m n J β i ≤ 16*(side n : ℝ)^2 * (1/2:ℝ)^side n)

def BKTTransition : Prop :=
  (∃ m : ℕ, ∀ J : ℝ, 0 < J → transition m J) ∧
  ∀ m : ℕ, 196 ≤ spin m → ∀ J : ℝ, 0 < J → transition m J ∧
    ∀ β : ℝ, (13 ≤ β*J ∨ 500 ≤ spin m ∧ 8/5 ≤ β*J ∨ 700 ≤ spin m ∧ 1 ≤ β*J) →
      ∀ i, criticalPhase m J β i

namespace Bose

/-- Local ceiling m+1. The limit m → ∞ is taken at each fixed volume. -/
def create (m : ℕ) (x : Site n) : Op m n := Matrix.of fun σ τ =>
  if (σ x).val = (τ x).val + 1 ∧ ∀ y, y ≠ x → σ y = τ y
  then Real.sqrt ((σ x).val : ℝ) else 0
def move (m : ℕ) (x y : Site n) := create m x * (create m y)ᵀ
def well (m : ℕ) (ν : ℕ) (x : Site n) : Op m n :=
  Matrix.diagonal (fun σ : State m n => (((σ x).val : ℝ)-ν)^2)

/-- Hopping 1, repulsion 2, chemical potential 2ν−1, additive constant ν² per site. -/
def hamiltonian (m n ν : ℕ) : Op m n :=
  (∑ x : Site n, well m ν x) - ∑ a : Arc n, move m (dst a) (src a)
def partition (m n ν : ℕ) (β : ℝ) :=
  (NormedSpace.exp ((-β) • hamiltonian m n ν)).trace
def numerator (m ν : ℕ) (β : ℝ) (x : Site n) :=
  (NormedSpace.exp ((-β) • hamiltonian m n ν) * move m 0 x).trace
def threaded (m n ν : ℕ) (i : Bool) (θ : ℝ) : COp m n :=
  (∑ x : Site n, well m ν x).map Complex.ofReal -
    ∑ a : Arc n, Complex.exp (θ * (cross i a : ℂ) * Complex.I) •
      (move m (dst a) (src a)).map Complex.ofReal

def angle (m n ν : ℕ) (β : ℝ) (i : Bool) (θ : ℝ) :=
  (NormedSpace.exp ((-(β : ℂ)) • threaded m n ν i θ)).trace.re
def grand (n ν : ℕ) (β : ℝ) := limUnder atTop (fun m => partition m n ν β)
def green (ν : ℕ) (β : ℝ) (x : Site n) :=
  (limUnder atTop (fun m => numerator m ν β x)) / grand n ν β
def angled (n ν : ℕ) (β : ℝ) (i : Bool) (θ : ℝ) :=
  limUnder atTop (fun m => angle m n ν β i θ)
def modulus (n ν : ℕ) (β : ℝ) (i : Bool) :=
  -deriv (deriv fun θ => Real.log (angled n ν β i θ)) 0

def count {m : ℕ} (σ : State m n) := ∑ x, (σ x).val
abbrev Sector (n k : ℕ) := {σ : State k n // count σ = k}
def sectorH (n k ν : ℕ) := (hamiltonian k n ν).submatrix
  (Subtype.val : Sector n k → _) (Subtype.val : Sector n k → _)
def sectorMove (k : ℕ) (x y : Site n) := (move k x y).submatrix
  (Subtype.val : Sector n k → _) (Subtype.val : Sector n k → _)
def sectorTwist (n k ν : ℕ) (i : Bool) (θ : ℝ) := (threaded k n ν i θ).submatrix
  (Subtype.val : Sector n k → _) (Subtype.val : Sector n k → _)
def sectorHeat (n k ν : ℕ) (β : ℝ) := NormedSpace.exp ((-β) • sectorH n k ν)

end Bose

namespace Bose

def shortRange (ν : ℕ) (β : ℝ) : Prop :=
  (∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ n, (∀ x : Site n, green ν β x ≤ C * Real.exp (-r * R x)) ∧
    ∀ i, modulus n ν β i ≤ C * (side n : ℝ)^2 * Real.exp (-r * side n)) ∧
  ∀ i, Tendsto (fun n => modulus n ν β i) atTop (𝓝 0)
def algebraicRange (ν : ℕ) (β : ℝ) : Prop :=
  ∃ c d p : ℝ, 0 < c ∧ 0 < d ∧ 0 < p ∧ ∀ n, (∀ i, d ≤ modulus n ν β i) ∧
    ∀ x : Site n, c * (1 + (R x : ℝ))^(-p) ≤ green ν β x

end Bose

open Bose in
def FullFock : Prop :=
  (∀ n (f : Site n → ℕ), ∃! σ : Sector n (∑ x, f x), ∀ x, (σ.val x).val = f x) ∧
  (∀ n k, Nonempty (Sector n k) ∧ ∀ (x y : Site n) (σ τ : Sector n k),
    sectorMove k x y σ τ = if ∀ z, (σ.val z).val + (if z = y then 1 else 0) =
      (τ.val z).val + (if z = x then 1 else 0) then
      Real.sqrt ((σ.val x).val:ℝ) * Real.sqrt ((τ.val y).val:ℝ) else 0) ∧
  ∀ (n ν : ℕ) (β : ℝ), 0 < β → 1 ≤ grand n ν β ∧
    Tendsto (fun m => partition m n ν β) atTop (𝓝 (grand n ν β)) ∧
    HasSum (fun k => (sectorHeat n k ν β).trace) (grand n ν β) ∧
    (∀ x : Site n, 0 < green ν β x ∧
      Tendsto (fun m => numerator m ν β x / partition m n ν β) atTop (𝓝 (green ν β x)) ∧
      HasSum (fun k => (sectorHeat n k ν β * sectorMove k 0 x).trace) (green ν β x * grand n ν β)) ∧
    ∀ (i : Bool) (θ : ℝ), (∀ k, (sectorTwist n k ν i θ).IsHermitian) ∧
      Tendsto (fun m => angle m n ν β i θ) atTop (𝓝 (angled n ν β i θ)) ∧
      HasSum (fun k => (NormedSpace.exp ((-(β:ℂ)) • sectorTwist n k ν i θ)).trace)
        (angled n ν β i θ : ℂ)

section
local instance boseAction : ContinuousSMul ℝ ℝ := ⟨continuous_mul⟩
open Bose

def BoseResponse : Prop :=
  ∀ (n ν : ℕ) (β : ℝ), 0 < β → ∀ i, (∀ θ, 0 < angled n ν β i θ ∧
    angled n ν β i θ ≤ grand n ν β ∧ angled n ν β i (-θ) = angled n ν β i θ) ∧
    angled n ν β i 0 = grand n ν β ∧ Function.Periodic (angled n ν β i) (2*Real.pi) ∧
    Differentiable ℝ (fun θ => Real.log (angled n ν β i θ)) ∧
    HasDerivAt (fun θ => Real.log (angled n ν β i θ)) 0 0 ∧
    HasDerivAt (deriv fun θ => Real.log (angled n ν β i θ)) (-modulus n ν β i) 0 ∧
    0 < modulus n ν β i ∧ Tendsto (fun m => -deriv (deriv (angle m n ν β i)) 0 /
      partition m n ν β) atTop (𝓝 (modulus n ν β i))
def BosePowerLaw : Prop :=
  ∀ (ν : ℕ) (β : ℝ), 0 < β →
    (∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ n (x : Site n), green ν β x ≤ C * (1+(R x:ℝ))^(-η)) ∧
    Tendsto (fun n => (∑ x : Site n, green ν β x) / (side n:ℝ)^2) atTop (𝓝 0)

def BoseBKT : Prop :=
  (∀ (ν : ℕ) (β : ℝ), 0 < β → ¬ (shortRange ν β ∧ algebraicRange ν β)) ∧
  (∀ (ν : ℕ) (β : ℝ), 0 < β → β ≤ 1/(1024*(100000000+(ν:ℝ))) → shortRange ν β ∧
    ∀ n, (∀ x : Site n, green ν β x ≤ 2 * β⁻¹ * (1/2:ℝ)^R x) ∧
      ∀ i, modulus n ν β i ≤ 16 * (side n : ℝ)^2 * (1/2:ℝ)^side n) ∧
  ∀ ν : ℕ, 2^15456 ≤ ν →
    (∀ β : ℝ, 1 ≤ β → algebraicRange ν β ∧ ∀ n, (∀ i, 3/10 ≤ modulus n ν β i) ∧
      ∀ x : Site n, ((ν:ℝ)/9) * (1+(R x:ℝ))^(-(1/2048):ℝ) ≤ green ν β x) ∧
    ∃ u v : ℝ, 0 < u ∧ u ≤ v ∧ v ≤ 1 ∧
      (∀ β, 0 < β → β < u → shortRange ν β) ∧ (∀ β > v, algebraicRange ν β) ∧
      (∀ s > u, ∃ β, u ≤ β ∧ β < s ∧ ¬ shortRange ν β) ∧
      (∀ s < v, ∃ β, 0 < β ∧ s < β ∧ β ≤ v ∧ ¬ algebraicRange ν β)

end

theorem model_faithfulness : ModelFaithfulness := by sorry
theorem thermal_response : ThermalResponse := by sorry
theorem mass_criterion : MassCriterion := by sorry
theorem all_spin_dichotomy : AllSpinDichotomy := by sorry
theorem power_law : PowerLaw := by sorry
theorem high_temperature : HotRegion := by sorry
theorem bkt_transition : BKTTransition := by sorry
theorem full_fock : FullFock := by sorry
theorem bose_response : BoseResponse := by sorry
theorem bose_power_law : BosePowerLaw := by sorry
theorem bose_bkt : BoseBKT := by sorry

end QXY
