module

public import QXY.Rectangle
public import QXY.Weighted

/-! Identification of the rectangular partition with the model in the public specification. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {n : ℕ}

theorem site_spin_up (m : ℕ) (x : Site n) :
    siteSpin m x false = complexify (raise m x) := by
  rw [raise_tensor]
  change atSlot x (complexify (plus m)) = complexify (atSlot x (plus m))
  ext σ τ
  rw [complexify_apply, slot_apply, slot_apply]
  split <;> simp [complexify_apply]

theorem site_spin_down (m : ℕ) (x : Site n) :
    siteSpin m x true = complexify (lower m x) := by
  rw [← show (!false) = true from rfl,← siteSpin_adjoint,site_spin_up]
  exact real_conjTranspose (raise m x)

theorem rectTip_eq (e : Bond n) : rectTip e = tip e := by
  rcases e with ⟨⟨x,y⟩,b⟩
  cases b <;> simp [rectTip,tip,step]

theorem edgeOp_square (m : ℕ) (a : Arc n) :
    edgeOp m (gridNet n n) a = complexify (hop m a) := by
  rcases a with ⟨e,b⟩
  cases b
  · simp [edgeOp,gridNet,rectTip_eq,hop,pair,dst,src,site_spin_up,site_spin_down]
  · rw [edgeOp,siteSpin,siteSpin,slot_comm (grid_noloop n n e)]
    change siteSpin m e.1 false * siteSpin m (rectTip e) true = _
    rw [rectTip_eq,site_spin_up,site_spin_down,← map_mul]
    rfl

theorem square_tag (i : Bool) (θ : ℝ) (a : Arc n) :
    tag (angles (if i then 0 else θ) (if i then θ else 0)) a = phase θ (cross i a) := by
  obtain ⟨⟨⟨x,y⟩,j⟩,b⟩ := a
  cases i <;> cases j <;> cases b <;>
    simp [tag,angles,seamX,seamY,lastCoord,phase,cross,coord,spinPhase,cis] <;>
    split <;> simp

theorem square_network (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) :
    network m (β*J) (gridNet n n) (tag (angles (if i then 0 else θ) (if i then θ else 0))) =
      (-(β:ℂ)) • twistedH m n J i θ := by
  rw [network,install,twistedH,smul_smul,neg_mul_neg,Complex.ofReal_mul]
  congr 1
  exact sum_congr rfl fun a _ => by rw [edgeOp_square,square_tag]; rfl

theorem square_box (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) :
    twistedZ m n J β i θ = boxZ m (β*J) n n θ 0 := by
  have he : twistedZ m n J β i θ =
      boxZ m (β*J) n n (if i then 0 else θ) (if i then θ else 0) :=
    congrArg (fun A => (exp A).trace.re) (square_network m n J β i θ).symm
  rw [he]
  cases i
  · rfl
  · exact boxZ_swap ..

theorem square_free (m n : ℕ) (J β : ℝ) :
    Z m n J β = freeZ m (β*J) n n := by
  rw [← zero_angle m n J β false, square_box]; rfl

theorem square_drop (m n : ℕ) (J β : ℝ) (i : Bool) :
    D m n J β i = dropX m (β*J) n n := by
  rw [D, square_box, square_free]; rfl

theorem twist_axis (m n : ℕ) (J β : ℝ) (i j : Bool) :
    twistedZ m n J β i = twistedZ m n J β j := by
  funext θ
  rw [square_box,square_box]

theorem U_axis (m n : ℕ) (J β : ℝ) (i j : Bool) :
    U m n J β i = U m n J β j := by
  rw [U,U,twist_axis _ _ _ _ i j]

end QXY
