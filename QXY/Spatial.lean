module

public import QXY.EqualG

/-! Spatial symmetries of the equal-time correlation on all periods. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Equiv

namespace QXY

variable {m n : ℕ}

abbrev Dir := Bool × Bool

def advance (x : Site n) (d : Dir) := if d.2 then x - step d.1 else x + step d.1

def arcCoord (n : ℕ) : Site n × Dir ≃ Arc n where
  toFun p := chooseArc p.1 p.2
  invFun a := (src a,a.1.2,a.2)
  left_inv := by
    rintro ⟨x,i,b⟩
    cases b <;> simp [src,chooseArc,tip]
  right_inv := choose_src

theorem hop_advance (m : ℕ) (x : Site n) (d : Dir) :
    hop m (arcCoord n (x,d)) = pair m (advance x d) x := by
  rcases d with ⟨i,b⟩
  cases b <;> simp [arcCoord,chooseArc,src,dst,advance,hop,tip]

def Spatial (e : Perm (Site n)) : Prop :=
  ∃ f : Perm Dir, ∀ x d, e (advance x d) = advance (e x) (f d)

theorem rename_pair (m : ℕ) (e : Perm (Site n)) (x y : Site n) :
    renameMat (renameSites (Digit m) e) (pair m x y) = pair m (e x) (e y) := by
  rw [pair,pair,map_mul,raise_tensor,lower_tensor,raise_tensor,lower_tensor]
  exact congrArg₂ (· * ·) (rename_slot e x (plus m)) (rename_slot e y (plus m)ᵀ)

theorem Spatial.evol_eq {e : Perm (Site n)} (h : Spatial e) (m : ℕ) (c : ℝ) :
    renameMat (renameSites (Digit m) e) (evol m n c) = evol m n c := by
  obtain ⟨f,hf⟩ := h
  rw [evol,rename_exp,kinetic_eq,map_smul,map_sum]
  congr 2
  rw [← Equiv.sum_comp (arcCoord n),← Equiv.sum_comp (arcCoord n) (hop m)]
  exact Fintype.sum_equiv (e.prodCongr f) _ _ fun ⟨x,d⟩ => by
    change _ = hop m (arcCoord n (e x,f d))
    rw [hop_advance,hop_advance,rename_pair,hf]

theorem Spatial.corr {e : Perm (Site n)} (h : Spatial e) (m : ℕ) (c : ℝ)
    (x y : Site n) : equalCorr m c x y = equalCorr m c (e x) (e y) := by
  apply mul_right_cancel₀ (part_pos m n c).ne'
  rw [equal_pair,equal_pair,← rename_trace (renameSites (Digit m) e),map_mul,h.evol_eq,rename_pair]

theorem equal_shift (m : ℕ) (c : ℝ) (x y v : Site n) :
    equalCorr m c x y = equalCorr m c (v+x) (v+y) := by
  have h : Spatial (Equiv.addLeft v) := by
    refine ⟨Equiv.refl _,fun u d => ?_⟩
    change v + advance u d = advance (v+u) d
    cases hd : d.2 <;> simp [advance,hd,add_assoc,add_sub_assoc]
  exact h.corr m c x y

theorem equal_difference (m : ℕ) (c : ℝ) (x y : Site n) :
    equalCorr m c x y = equalCorr m c 0 (y-x) := by
  simpa only [neg_add_cancel,sub_eq_neg_add] using equal_shift m c x y (-x)

theorem equal_neg (m : ℕ) (c : ℝ) (x : Site n) :
    equalCorr m c 0 (-x) = equalCorr m c 0 x := by
  have h := equal_difference m c x 0
  rw [zero_sub] at h
  exact h.symm.trans (corr_symm m c 0 x 0)

theorem equal_swap (m : ℕ) (c : ℝ) (x : Site n) :
    equalCorr m c 0 x = equalCorr m c 0 x.swap := by
  have h : Spatial (Equiv.prodComm (Coord n) (Coord n)) := by
    refine ⟨⟨fun d => (!d.1,d.2),fun d => (!d.1,d.2),by intro d; simp,by intro d; simp⟩,?_⟩
    rintro ⟨u,v⟩ ⟨i,b⟩
    cases b <;> cases i <;> rfl
  exact h.corr m c 0 x

theorem equal_reflect (m : ℕ) (c : ℝ) (x y : Coord n) :
    equalCorr m c 0 (x,y) = equalCorr m c 0 (x,-y) := by
  let f : Dir → Dir := fun d => (d.1,if d.1 then !d.2 else d.2)
  have hf : Function.Involutive f := by
    rintro ⟨i,b⟩
    cases i <;> simp [f]
  let g : Site n → Site n := fun p => (p.1,-p.2)
  have hg : Function.Involutive g := by intro p; simp [g]
  have h : Spatial (Function.Involutive.toPerm g hg) := by
    refine ⟨Function.Involutive.toPerm f hf,?_⟩
    rintro ⟨u,v⟩ ⟨i,b⟩
    change g (advance (u,v) (i,b)) = advance (u,-v) (f (i,b))
    cases b <;> cases i <;> simp [advance,step,g,f,sub_eq_add_neg,add_comm]
  have h₀ : (Function.Involutive.toPerm g hg) 0 = 0 := by change ((0:Coord n),-(0:Coord n)) = (0,0); rw [neg_zero]
  have h₁ := h.corr m c 0 (x,y)
  rw [h₀] at h₁
  exact h₁

end QXY
