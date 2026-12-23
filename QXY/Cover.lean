module

public import QXY.Network

/-! The two-sheeted graph, with an arbitrary set of crossed edges. The sheet index of
a lifted edge labels its terminal endpoint. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace
open scoped Kronecker

namespace QXY

variable {X E D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Fintype E]

def fuse (X D : Type) : (X × Bool → D) ≃ (X → D × D) where
  toFun σ x := (σ (x,false),σ (x,true))
  invFun τ p := if p.2 then (τ p.1).2 else (τ p.1).1
  left_inv σ := by funext ⟨x,b⟩; cases b <;> rfl
  right_inv τ := rfl

theorem fuse_tensor (f : X × Bool → Mat D ℂ) :
    renameMat (fuse X D) (tensor f) =
      tensor (fun x => f (x,false) ⊗ₖ f (x,true)) := by
  apply rename_ext
  intro σ τ
  simp only [tensor,Matrix.of_apply,Fintype.prod_prod_type,Fintype.prod_bool,
    kroneckerMap_apply,fuse,Equiv.coe_fn_mk]
  exact prod_congr rfl fun _ _ => mul_comm _ _

theorem fuse_slot (x : X) (b : Bool) (A : Mat D ℂ) :
    renameMat (fuse X D) (atSlot (x,b) A) = duplicated b (atSlot x A) := by
  rw [dup_slot]
  change renameMat _ (tensor (here (x,b) A)) = tensor (here x (replica b A))
  rw [fuse_tensor]
  congr 1
  funext y
  cases b <;> by_cases h : y = x <;> simp [here,h,replica_zero,replica_one]

def switchSheet (s b : Bool) := if s then !b else b

def cover (g : Net E X) (s : E → Bool) : Net (E × Bool) (X × Bool) :=
  fun p t => (g p.1 t, if t then p.2 else switchSheet (s p.1) p.2)

omit [Fintype X] [DecidableEq X] [Fintype E] in
theorem cover_loopless {g : Net E X} (h : NoLoop g) (s : E → Bool) : NoLoop (cover g s) :=
  fun a he => h a.1 (congrArg Prod.fst he)

def crossedTerm (m : ℕ) (g : Net E X) (e : E) (s b j : Bool) :=
  duplicated j (siteSpin m (g e true) b) *
    duplicated (switchSheet s j) (siteSpin m (g e false) (!b))

omit [Fintype E] in
theorem fuse_edge (m : ℕ) (g : Net E X) (s : E → Bool) (e : E) (b j : Bool) :
    renameMat (fuse X (Digit m)) (edgeOp m (cover g s) ((e,j),b)) =
      crossedTerm m g e (s e) b j := by
  simp [edgeOp, siteSpin, cover, map_mul, fuse_slot, crossedTerm]

def twoSheet (m : ℕ) (c : ℝ) (g : Net E X) (s : E → Bool) (u : Tags (E × Bool)) :=
  (c:ℂ) • ∑ e, ∑ b, ∑ j, u ((e,j),b) • crossedTerm m g e (s e) b j

theorem fuse_network (m : ℕ) (c : ℝ) (g : Net E X) (s : E → Bool) (u : Tags (E × Bool)) :
    renameMat (fuse X (Digit m)) (network m c (cover g s) u) = twoSheet m c g s u := by
  simp only [network,install,map_smul,map_sum,Fintype.sum_prod_type,fuse_edge,twoSheet]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

theorem cover_trace (m : ℕ) (c : ℝ) (g : Net E X) (s : E → Bool) (u : Tags (E × Bool)) :
    netZ m c (cover g s) u = (exp (twoSheet m c g s u)).trace.re :=
  congrArg Complex.re (rename_partition _ (fuse_network m c g s u))

def separateTags (u v : Tags E) : Tags (E × Bool) :=
  fun a => if a.1.2 then v (a.1.1,a.2) else u (a.1.1,a.2)

def plainSheets (E : Type) : E → Bool := fun _ => false

theorem plain_network (m : ℕ) (c : ℝ) (g : Net E X) (u v : Tags E) :
    twoSheet m c g (plainSheets E) (separateTags u v) =
    duplicated false (network m c g u) + duplicated true (network m c g v) := by
  simp only [twoSheet, plainSheets, separateTags,network,install,Fintype.sum_prod_type,
    map_smul,map_sum, ← smul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_bool,add_comm]
  simp [edgeOp,crossedTerm,switchSheet,map_mul]

theorem plain_partition (m : ℕ) (c : ℝ) {g : Net E X} (h : NoLoop g) {u v : Tags E}
    (hu : Paired u) (hv : Paired v) :
    netZ m c (cover g (plainSheets E)) (separateTags u v) = netZ m c g u * netZ m c g v := by
  rw [cover_trace,plain_network,dup_partition,← netZ_complex _ _ h hu, ← netZ_complex _ _ h hv,
    ← Complex.ofReal_mul,Complex.ofReal_re]

def common (u : Tags E) : Tags (E × Bool) := fun a => u (a.1.1,a.2)

theorem plain_square (m : ℕ) (c : ℝ) {g : Net E X} (h : NoLoop g) {u : Tags E}
    (hu : Paired u) :
    netZ m c (cover g (plainSheets E)) (common u) = netZ m c g u ^ 2 := by
  have he : common u = separateTags u u := by funext a; simp [common,separateTags]
  rw [he,plain_partition m c h hu hu,sq]

end QXY
