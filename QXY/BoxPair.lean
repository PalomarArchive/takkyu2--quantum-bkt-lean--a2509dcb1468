module

public import QXY.ThermalHS
public import QXY.Twin

/-! Equal-time pair traces in rectangles and their square-lattice meaning. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

namespace QXY

variable {m n p : ℕ}

def boxGen (m : ℕ) (c : ℝ) (n p : ℕ) := network m c (gridNet n p) (neutral _)
def pairTrace (m : ℕ) (c : ℝ) (x y : Rect n p) (i j : Bool) : ℂ :=
  (exp (boxGen m c n p) * (siteSpin m x i * siteSpin m y j)).trace

theorem boxGen_zero (m : ℕ) (c : ℝ) (n p : ℕ) :
    boxGen m c n p = network m c (gridNet n p) (tag (angles 0 0)) := by
  rw [show angles (n := n) (p := p) 0 0 = fun _ => 0 by funext; simp [angles],tag_zero]; rfl

theorem boxGen_star (m : ℕ) (c : ℝ) (n p : ℕ) : (boxGen m c n p).IsHermitian :=
  network_hermitian m c (grid_noloop n p) (neutral_paired _)

theorem boxGen_free (m : ℕ) (c : ℝ) (n p : ℕ) :
    (exp (boxGen m c n p)).trace.re = freeZ m c n p := by rw [freeZ_eq]; rfl

theorem pairTrace_le (m : ℕ) (c : ℝ) (x y : Rect n p) (i j : Bool) :
    ‖pairTrace m c x y i j‖ ≤ cap m ^ 2 * freeZ m c n p := by
  rw [← boxGen_free,sq]
  exact thermal_hbound (boxGen_star ..) (mul_self_nonneg _)
    ((spin_hbound m x i).mul (spin_hbound m y j))

theorem pairTrace_swap (m : ℕ) (c : ℝ) (x y : Rect n p) (i j : Bool) :
    pairTrace m c x y i j = pairTrace m c x.swap y.swap i j := by
  have he : renameMat (renameSites (Digit m) (Equiv.prodComm _ _)) (boxGen m c n p) =
      boxGen m c p n := by
    refine network_rename m c _ (swapEdge n p) ?_ (fun _ _ => rfl)
    rintro ⟨⟨u,v⟩,b⟩ r
    cases b <;> cases r <;> rfl
  rw [pairTrace,← rename_trace (renameSites (Digit m) (Equiv.prodComm _ _)),map_mul,rename_exp,
    he,map_mul,siteSpin,siteSpin,rename_slot,rename_slot]
  rfl

theorem complexify_exp {D : Type} [Fintype D] [DecidableEq D] (A : Mat D ℝ) :
    complexify (exp A) = exp (complexify A) := by
  apply map_exp
  refine continuous_matrix fun i j => ?_
  simp only [complexify_apply]
  fun_prop

theorem complexify_trace {D : Type} [Fintype D] [DecidableEq D] (A : Mat D ℝ) :
    (complexify A).trace = (A.trace:ℂ) := by
  simp only [trace,diag_apply,complexify_apply,Complex.ofReal_sum]

theorem boxGen_square (m n : ℕ) (c : ℝ) :
    boxGen m c n n = complexify (gen m n (fun _ => c)) := by
  simp only [boxGen,network,install,neutral,one_smul,gen,Finset.smul_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [edgeOp_square]
  ext σ τ
  simp [Matrix.smul_apply,complexify_apply]

theorem square_pair (m : ℕ) (J β : ℝ) (x : Site n) :
    pairTrace m (β*J) 0 x false true = ((G m J β x * Z m n J β : ℝ):ℂ) := by
  have hz : Z m n J β ≠ 0 := by rw [square_free]; exact (freeZ_pos ..).ne'
  rw [pairTrace,G,div_mul_cancel₀ _ hz,boxGen_square,site_spin_up,site_spin_down,
    ← complexify_exp,← map_mul,← map_mul,complexify_trace,heat_eq]
  rfl

end QXY
