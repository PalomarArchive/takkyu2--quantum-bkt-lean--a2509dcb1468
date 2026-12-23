module

public import QXY.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Amplify an arbitrary set of polar restrictions and apply the square chessboard inequality. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix NormedSpace

variable {m n : ℕ} {c q : ℝ}

def polarFactor (q : ℝ) (b : Bool) (j : Digit m) :=
  if b then q⁻¹ * bit (Far j) else 1

def polarTile (m : ℕ) (q : ℝ) (b : Bool) : Mat (Digit m) ℂ :=
  diagonal fun j => (polarFactor q b j : ℂ)

theorem polar_mirror (m : ℕ) (q : ℝ) : SymTiles (polarTile m q) := by
  intro b i j
  by_cases h : i = j
  · subst j
    have he : polarFactor q b i.rev = polarFactor q b i := by
      rw [polarFactor,polarFactor,far_rev]
    simp [polarTile,he]
  simp [polarTile,h]

theorem tile_tensor (q : ℝ) (f : Site n → Bool) (m : ℕ) :
    tensor (polarTile m q ∘ f) =
      diagonal (fun σ : State m n => ((∏ x, polarFactor q (f x) (σ x):ℝ):ℂ)) := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    simp [polarTile,tensor,Complex.ofReal_prod]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  rw [diagonal_apply_ne _ h,tensor,Matrix.of_apply]
  exact prod_eq_zero (mem_univ x) (by simp [polarTile,hx])

theorem tile_eval (q : ℝ) (f : Site n → Bool) (m : ℕ) (c : ℝ) :
    tiling m c (polarTile m q) f =
      ∑ σ, evol m n c σ σ * ∏ x, polarFactor q (f x) (σ x) := by
  rw [tiling,boxGen_square,← complexify_exp,tile_tensor,trace,Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [diag_apply,mul_diagonal,complexify_apply,← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

def Polar (S : Finset (Site n)) (σ : State m n) := ∀ x ∈ S, Far (σ x)

def polarTrace (m : ℕ) (c : ℝ) (S : Finset (Site n)) :=
  ∑ σ, evol m n c σ σ * bit (Polar S σ)

theorem polar_bit (S : Finset (Site n)) (σ : State m n) :
    (∏ x ∈ S, bit (Far (σ x))) = bit (Polar S σ) := by
  by_cases h : Polar S σ
  · rw [bit_true h]
    exact prod_eq_one fun x hx => bit_true (h x hx)
  rw [bit_false h]
  unfold Polar at h
  push Not at h
  obtain ⟨x,hx,he⟩ := h
  exact prod_eq_zero hx (bit_false he)

theorem tile_subset (q : ℝ) (S : Finset (Site n)) (m : ℕ) (c : ℝ) :
    tiling m c (polarTile m q) (fun x => decide (x ∈ S)) =
      polarTrace m c S / q^S.card := by
  rw [tile_eval,polarTrace,sum_div]
  refine sum_congr rfl fun σ _ => ?_
  simp only [polarFactor,decide_eq_true_eq,prod_ite_mem,univ_inter,prod_mul_distrib,
    prod_const,polar_bit,inv_pow,div_eq_mul_inv]
  ring

theorem polar_spread (hn : Even (side n)) (hc : 0 ≤ c) (hq : 0 < q)
    (ht : polarTrace m c (univ : Finset (Site n)) ≤
      q^Fintype.card (Site n) * part m n c) (S : Finset (Site n)) :
    polarTrace m c S ≤ q^S.card * part m n c := by
  obtain ⟨b,hb⟩ := board_square hn hc (polar_mirror m q) (fun x => decide (x ∈ S))
  rw [tile_subset] at hb
  rw [mul_comm,← div_le_iff₀ (pow_pos hq _)]
  refine hb.trans ?_
  cases b
  · rw [tile_eval]
    simp only [polarFactor,Bool.false_eq_true,ite_false,prod_const_one,mul_one]
    exact le_rfl
  have he : (fun _ : Site n => true) = fun x => decide (x ∈ (univ : Finset (Site n))) := by
    ext; simp
  rw [he,tile_subset,card_univ,div_le_iff₀ (pow_pos hq _),mul_comm (part ..)]
  exact ht

theorem extreme_tail {p : Settings} {a b : ℝ} (hn : Even (side n)) (hl : Large p m)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : polarTrace m (a+b) (univ : Finset (Site n)) ≤
      quota p ^ Fintype.card (Site n) * part m n (a+b)) :
    StrictLight a (exterior m n hb) (exceptional (exterior m n hb)) := by
  intro S hs
  let P (σ : State m n) := ∀ x ∈ S, ¬Central m (σ x).val
  change observe a (exterior m n hb) (fun i _ => P i.1.1) < _
  rw [see_initial ha hb,amount_eq ha hb]
  refine lt_of_le_of_lt (le_trans ?_
    (polar_spread hn (add_nonneg ha hb) (quota_pos p) ht S)) ?_
  · refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (bit_mono (fun h x hx => far_of_out hl (h x hx))) ?_
    exact (gen_nn (fun _ => add_nonneg ha hb) m).heat σ σ
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (quota_lt p) (quota_pos p).le (card_pos.mpr hs).ne') (part_pos ..)

end QXY.Ray
