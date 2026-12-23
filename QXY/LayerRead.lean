module

public import QXY.ScaledLetter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local chronological path formula with an arbitrary final shot. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix QXY.Ray

variable {n m ν : ℕ} {u : Site n → ℝ}

abbrev Diary (n : ℕ) := List (Event (Glyph n))

def displacement (x : Site n) (l : Diary n) := (l.map fun e => jumpAt x e.label).sum
def offset (x : Site n) (l : Diary n) (e : Event (Glyph n)) :=
  (l.map fun b => if b < e then jumpAt x b.label else 0).sum

def entry (m ν : ℕ) (u : Site n → ℝ) (x : Site n) (l : Diary n) (q : Shot n) (v b : ℝ) :=
  (l.map fun e => valueAt m ν u x e.label (v + offset x l e)).prod *
    (tipFactor m ν x q (v + displacement x l) * bit (v + displacement x l + kick x q = b))

variable {l : Diary n} {e : Event (Glyph n)}

theorem offset_first (x : Site n) (h : ∀ w ∈ l, e < w) : offset x (e::l) e = 0 := by
  have he : l.map (fun w => if w < e then jumpAt x w.label else 0) =
      l.map (fun _ => (0:ℝ)) := List.map_congr_left fun w hw => ite_eq_right (h w hw).not_gt
  simp [offset,he]

theorem entry_cons (m ν : ℕ) (u : Site n → ℝ) (x : Site n) (h : ∀ w ∈ l, e < w)
    (q : Shot n) (v b : ℝ) :
    entry m ν u x (e::l) q v b = valueAt m ν u x e.label v *
      entry m ν u x l q (v + jumpAt x e.label) b := by
  have he (w) (hw : w ∈ l) : v + offset x (e::l) w = v+jumpAt x e.label + offset x l w := by
    simp [offset,h w hw,add_assoc]
  have hg : displacement x (e::l) = jumpAt x e.label + displacement x l := rfl
  rw [entry,entry,List.map_cons,List.prod_cons,offset_first x h,add_zero,hg,
    ← add_assoc v,mul_assoc]
  congr 2
  exact congrArg List.prod (List.map_congr_left fun w hw => by rw [he w hw])

def localRun (m ν : ℕ) (u : Site n → ℝ) (x : Site n) (v : List (Glyph n)) (q : Shot n) :=
  (v.map (onSite m ν u x)).prod * endUnit m ν x q

theorem entry_value (ν : ℕ) (u : Site n → ℝ) (x : Site n) (hl : l.Pairwise (· < ·))
    (q : Shot n) (r b : Digit m) :
    localRun m ν u x (l.map Event.label) q r b = entry m ν u x l q r.val b.val := by
  induction l generalizing r with
  | nil =>
    have he := end_action ν x q r (fun v => bit (v = b.val))
    have hh (c : Digit m) : bit ((c.val:ℝ) = b.val) = if c = b then 1 else 0 :=
      by simp [bit,Fin.ext_iff]
    simp only [hh,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at he
    simpa [localRun,entry,displacement] using he
  | cons e l ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hl
    rw [localRun,List.map_cons,List.map_cons,List.prod_cons,mul_assoc,← localRun,
      Matrix.mul_apply,entry_cons m ν u x hh]
    simp only [ih ht]
    exact onSite_action ν u x e.label r (fun v => entry m ν u x l q v b.val)

def layer (m ν : ℕ) (u : Site n → ℝ) (v : List (Glyph n)) (q : Shot n) :=
  ((ν:ℝ)⁻¹)^v.length • (run m ν (room m ν) u v * endOp m ν q)

theorem layer_tensor (hu : Slots u) (m ν : ℕ) (v : List (Glyph n)) (q : Shot n) :
    layer m ν u v q = tensor (fun x => localRun m ν u x v q) := by
  induction v with
  | nil => simpa [layer,run,localRun] using endOp_tensor m ν q
  | cons a v ih =>
    have he : layer m ν u (a::v) q = ((ν:ℝ)⁻¹ • letter m ν (room m ν) u a) * layer m ν u v q := by
      simp only [layer,run,List.map_cons,List.prod_cons,List.length_cons,pow_succ',
        Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_assoc]
      rw [mul_comm ((ν:ℝ)⁻¹) _]
    rw [he,ih,scaled_tensor hu,tensor_mul]
    simp only [localRun,List.map_cons,List.prod_cons,mul_assoc]

end QXY.Bose
