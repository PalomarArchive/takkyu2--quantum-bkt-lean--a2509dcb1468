module

public import QXY.TransferStar

/-! Exact order of the horizontal intervals between two marked columns. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {n m p k : ℕ} {D : Type} [Fintype D] [DecidableEq D]

theorem pair_list {A : Type} {a b N : ℕ} (he : a+b+2 = N) (f : Fin N → A) (B C T : A)
    (h : ∀ i, f i = if i.val = 0 then B else if i.val = a+1 then C else T) :
    List.ofFn f = B :: (List.replicate a T ++ C :: List.replicate b T) := by
  apply List.ext_getElem
  · simp; omega
  intro i h₁ _
  rw [List.getElem_ofFn,h]
  cases i with
  | zero => simp
  | succ i =>
    rw [List.getElem_cons_succ,List.getElem_append]
    simp only [List.length_replicate,Nat.succ_ne_zero,ite_false,Nat.succ.injEq]
    by_cases hi : i < a
    · simp [hi,show i ≠ a by omega]
    by_cases e : i = a
    · subst i; simp
    obtain ⟨j,hj⟩ : ∃ j, i-a = j+1 := ⟨i-a-1,by omega⟩
    simp [e,hi,hj]

theorem cycle_pair {x : Coord n} (hx : x ≠ 0) (f : Coord n → Mat D ℂ)
    (B C T : Mat D ℂ) (h : ∀ z, f z = if z = 0 then B else if z = x then C else T) :
    (cycleProd f).trace = (T^(x.val-1) * C * T^(side n-x.val-1) * B).trace := by
  have hp := ZMod.val_lt x
  have hx' := (ZMod.val_eq_zero x).not.mpr hx
  have ht : x.val-1+(side n-x.val-1)+2 = side n := by omega
  have hg (i : Fin (side n)) :
      (f ∘ zIndex n) i = if i.val = 0 then B else if i.val = x.val-1+1 then C else T := by
    simp only [Function.comp_apply,h,ZMod.val_zero,← (ZMod.val_injective (side n)).eq_iff,zIndex_val,
      show x.val-1+1 = x.val by omega]
  rw [cycleProd,pair_list ht _ B C T hg,List.prod_cons,List.prod_append,List.prod_cons,
    List.prod_replicate,List.prod_replicate,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem double_site (m k : ℕ) (c : ℝ) {x : Coord n} (hx : x ≠ 0)
    (y z : Coord p) (i j : Bool) :
    (cycleProd (fun u : Coord n => seamColumn 0 u (columnMat k c 0
      ((here 0 (siteSpin m y i) u) * (here x (siteSpin m z j) u))))).trace =
      (TM m p k c 0 ^ (x.val-1) * insertionMat m k c z j *
        TM m p k c 0 ^ (side n-x.val-1) * insertionMat m k c y i).trace := by
  apply cycle_pair hx
  intro u
  have he (A : Mat (Record p k) ℂ) : seamColumn 0 u A = A := by
    ext s t
    simp [seamColumn,vAngles,phase]
  rw [he]
  by_cases hu : u = 0
  · subst u; simp [here,hx.symm,insertionMat]
  by_cases hux : u = x
  · subst u; simp [here,hx,insertionMat]
  simp [hu,hux,here,TM]

end QXY
