module

public import QXY.WordCompare
public import QXY.Twist

/-! The same spin Hamiltonian on a finite oriented bond set. Each bond includes both hops. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace
open scoped ComplexConjugate Matrix.Norms.Operator

namespace QXY

abbrev Net (E X : Type) := E → Bool → X
abbrev Spins (m : ℕ) (X : Type) := X → Digit m
abbrev SpinMat (m : ℕ) (X : Type) := Mat (Spins m X) ℂ
abbrev Tags (E : Type) := E × Bool → ℂ

variable {X Y E F : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype F]

def siteSpin (m : ℕ) (x : X) (b : Bool) := atSlot x (spinOp m (branch b))

def edgeOp (m : ℕ) (g : Net E X) (a : E × Bool) : SpinMat m X :=
  siteSpin m (g a.1 true) a.2 * siteSpin m (g a.1 false) (!a.2)

def network (m : ℕ) (c : ℝ) (g : Net E X) (u : Tags E) := install c (edgeOp m g) u

def netZ (m : ℕ) (c : ℝ) (g : Net E X) (u : Tags E) := realZ c (edgeOp m g) u

def NoLoop (g : Net E X) : Prop := ∀ e, g e true ≠ g e false

def Paired (u : Tags E) : Prop := ∀ e b, conj (u (e,b)) = u (e,!b)

def neutral (E : Type) : Tags E := fun _ => 1

theorem neutral_paired (E : Type) : Paired (neutral E) := by intro e b; simp [neutral]

omit [Fintype E] in
theorem edge_rename (m : ℕ) (g : Net E X) (e : X ≃ Y) (a : E × Bool) :
    renameMat (renameSites (Digit m) e) (edgeOp m g a) =
      edgeOp m (fun j b => e (g j b)) a := by
  simp only [edgeOp, siteSpin, map_mul, rename_slot]

theorem network_rename (m : ℕ) (c : ℝ) (e : X ≃ Y) (r : E ≃ F)
    {g : Net E X} {f : Net F Y} {u : Tags E} {v : Tags F}
    (h : ∀ j b, e (g j b) = f (r j) b) (k : ∀ j b, u (j,b) = v (r j,b)) :
    renameMat (renameSites (Digit m) e) (network m c g u) = network m c f v := by
  simp only [network,install,map_smul,map_sum,edge_rename]
  congr 1
  refine Fintype.sum_equiv (r.prodCongr (Equiv.refl _)) _ _ fun ⟨j,b⟩ => ?_
  simp [edgeOp,h,k]

theorem netZ_rename (m : ℕ) (c : ℝ) (e : X ≃ Y) (r : E ≃ F)
    {g : Net E X} {f : Net F Y} {u : Tags E} {v : Tags F}
    (h : ∀ j b, e (g j b) = f (r j) b) (k : ∀ j b, u (j,b) = v (r j,b)) :
    netZ m c g u = netZ m c f v :=
  congrArg Complex.re (rename_partition _ (network_rename m c e r h k))

theorem siteSpin_adjoint (m : ℕ) (x : X) (b : Bool) :
    (siteSpin m x b)ᴴ = siteSpin m x (!b) := by
  ext σ τ
  simp only [siteSpin,conjTranspose_apply,slot_apply]
  have h : (∀ y, y ≠ x → τ y = σ y) ↔ ∀ y, y ≠ x → σ y = τ y :=
    ⟨fun e y g => (e y g).symm, fun e y g => (e y g).symm⟩
  by_cases e : ∀ y, y ≠ x → τ y = σ y
  · rw [ite_eq_left e,ite_eq_left (h.mp e)]
    cases b <;> simp [spinOp,branch,ladderC]
  rw [ite_eq_right e,ite_eq_right (mt h.mpr e),star_zero]

omit [Fintype E] in
theorem edge_adjoint (m : ℕ) {g : Net E X} (h : NoLoop g) (e : E) (b : Bool) :
    (edgeOp m g (e,b))ᴴ = edgeOp m g (e,!b) := by
  rw [edgeOp,edgeOp,conjTranspose_mul, siteSpin_adjoint,siteSpin_adjoint]
  exact slot_comm (h e).symm _ _

theorem network_hermitian (m : ℕ) (c : ℝ) {g : Net E X} {u : Tags E}
    (h : NoLoop g) (k : Paired u) : (network m c g u).IsHermitian := by
  unfold Paired at k
  rw [IsHermitian,network,install,conjTranspose_smul,conjTranspose_sum]
  simp only [Complex.star_def,Complex.conj_ofReal,Fintype.sum_prod_type,Fintype.sum_bool,
    conjTranspose_smul,k,edge_adjoint m h,Bool.not_true,Bool.not_false]
  congr 1
  exact sum_congr rfl fun _ _ => add_comm _ _

theorem netZ_pos (m : ℕ) (c : ℝ) {g : Net E X} {u : Tags E} (h : NoLoop g) (k : Paired u) :
    0 < netZ m c g u := (exp_hermitian_strict (network_hermitian m c h k)).1

theorem netZ_complex (m : ℕ) (c : ℝ) {g : Net E X} {u : Tags E} (h : NoLoop g) (k : Paired u) :
    (netZ m c g u : ℂ) = (exp (network m c g u)).trace :=
  Complex.ext rfl (exp_hermitian_strict (network_hermitian m c h k)).2.symm

end QXY
