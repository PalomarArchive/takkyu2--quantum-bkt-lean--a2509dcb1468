module

public import QXY.PasteBounds
public import QXY.DualKey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identification of the bond energy in each chart, including across the period seam. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open QXY.Rough
variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {p : ℤ} {A : Finset (Site n)} {c d : Site n} {e : Edge} {q : Bond n}

variable {G : Charts n}

theorem curl_delta (hf : Lifted n p f) (v : Plane) (i : Bool) :
    curl n f (project n v,i) ^ 2 = (f v - f (v-delta i))^2 := by
  have h₁ := lifted_equal hf (project_pick (project n v))
  have h₂ := lifted_equal hf (x:=pick (project n v)-delta i) (y:=v-delta i)
    (by rw [map_sub,project_pick,map_sub])
  rw [Prod.snd_sub,Prod.snd_sub,Int.cast_sub,Int.cast_sub] at h₂
  cases i
  · rw [curl_at]
    change (f (pick (project n v))-f (pick (project n v)-delta false))^2 = _
    rw [h₁,h₂]
    ring
  rw [curl_at]
  change (f (pick (project n v)-delta true)-f (pick (project n v)))^2 = _
  rw [h₁,h₂]
  ring

theorem curl_key (hf : Lifted n p f) (he : e ∈ edges h) (c : Site n) :
    curl n f (key (c,e))^2 = (view f c e.1-view f c e.2)^2 := by
  have ht := asEdge (in_edges.mp he).1.1
  unfold key
  dsimp only
  rw [curl_delta hf,add_sub_assoc]
  unfold view
  have hw (x : Plane) (i : Bool) (a : Edge) (ha : Represents x i a) :
      (f (pick c+x)-f (pick c+(x-delta i)))^2 =
      (f (pick c+a.1)-f (pick c+a.2))^2 := by
    rcases ha with rfl|rfl
    · rfl
    dsimp
    ring
  exact hw _ _ _ ht

def band (A : Finset (Site n)) (h : ℕ) := (A ×ˢ edges h).image key

theorem edge_exists (x : Plane) (i : Bool) (hx : lev x ≤ h) (hy : lev (x-delta i) ≤ h) :
    ∃ e ∈ edges h, Represents x i e := by
  have hn : neighbor x (x-delta i) := by
    cases i <;> simp [neighbor,stepTo,delta,unitH,unitV]
  rcases hn.orient with he|he
  · exact ⟨(x,x-delta i),in_edges.mpr ⟨he,hx⟩,.inl rfl⟩
  exact ⟨(x-delta i,x),in_edges.mpr ⟨he,hy⟩,.inr rfl⟩

theorem band_member (hu : project n u ∈ A) (hl : sep u (left q) ≤ h)
    (hr : sep u (right q) ≤ h) : q ∈ band A h := by
  have hv : lev (pick q.1-u) ≤ h ∧ lev (pick q.1-u-delta q.2) ≤ h := by
    rw [sub_right_comm,lev_sep,lev_sep,sep_symm,sep_symm _ u]
    cases ht : q.2 <;> simp [left,right,delta,ht] at hl hr ⊢ <;> exact ⟨by assumption,by assumption⟩
  obtain ⟨e,he,ha⟩ := edge_exists _ _ hv.1 hv.2
  refine mem_image.mpr ⟨(project n u,e),mem_product.mpr ⟨hu,he⟩,?_⟩
  simp only [key,ha.decode.1,ha.decode.2,proj_offset,map_sub,project_pick,add_sub_cancel,Prod.mk.eta]

theorem Placed.untouched (hp : Placed A r h w L f g G) (hq : q ∉ band A h) :
    curl n g q = curl n f q := by
  have hv := (dual_ends q).1
  have hl : outside A h (project n (left q)) := by
    by_contra he
    obtain ⟨u,hu,hs⟩ := covered he
    exact hq (band_member hu hs.le (by have := sep_tri u (left q) (right q); omega))
  have hr : outside A h (project n (right q)) := by
    by_contra he
    obtain ⟨u,hu,hs⟩ := covered he
    rw [sep_symm] at hv
    exact hq (band_member hu (by have := sep_tri u (right q) (left q); omega) hs.le)
  rw [curl_at,curl_at,hp.fixed _ hl,hp.fixed _ hr]

theorem Spaced.cost (ha : Spaced A h) (hf : Lifted n p f) :
    ∑ q ∈ band A h, curl n f q ^ 2 = ∑ c ∈ A, series (edges h) (view f c) := by
  rw [band,sum_image ha.key_inj,sum_product]
  exact sum_congr rfl fun c _ => sum_congr rfl fun _ he => curl_key hf he c

theorem Placed.cost (hp : Placed A r h w L f g G) (hf : Lifted n p f)
    (ha : Spaced A h) (hw : 1 ≤ w) : energy (curl n g) ≤ w^2 * energy (curl n f) := by
  unfold Ray.energy
  rw [← sum_add_sum_compl (band A h),← sum_add_sum_compl (band A h) (fun q => (curl n f q)^2),
    mul_add,ha.cost hf,ha.cost (hp.lift hf),mul_sum]
  apply add_le_add
  · refine sum_le_sum fun c hc => le_trans ?_ (hp.repair c hc).cost
    apply le_of_eq
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hu,hv⟩ := in_edges.mp he
    simp only [view,hp.frame c hc _ hv,hp.frame c hc _ (hu.lower.trans hv)]
  refine le_trans ?_ (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (one_le_pow₀ hw))
  exact (sum_congr rfl fun _ he => congrArg (·^2) (hp.untouched (mem_compl.mp he))).le

end QXY.Rings
