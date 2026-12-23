module

public import QXY.Incline
public import QXY.LineSplit
public import QXY.Gauss
public import QXY.Coins
public import QXY.Certify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local replacement law on integer currents with prescribed sources and a fixed winding offset. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

structure Ground (n : ℕ) where
  w : Stream n → ℝ
  pos : ∀ x, 0 < w x
  shift : ℝ

variable {n : ℕ} (M : Ground n)

def Ground.W (x : Stream n) := flux n x + M.shift

def Split (t : Stream n) (q : Chance) :=
  ∀ (d : ℕ) [NeZero d] a, Density M.w a → Period a t →
    ∃ p b, Density M.w p ∧ Density M.w b ∧
      count M.w M.W p 0 = (1-q.prob)*count M.w M.W a 0 ∧
      count M.w M.W b 0 = q.prob*count M.w M.W a 0 ∧
      score M.w M.W p + score M.w M.W b = score M.w M.W a ∧
      (∀ s (k : ℤ), Period a (s-((k:ℝ)/d) • t) → Period p s) ∧
      ∀ s, Period a s → (∀ e, s e = 0 ∨ t e = 0) → Period b s

def Pays (E : ℝ) (q : Chance) :=
  ∀ t, flux n t = 0 → energy t ≤ E → (∀ e, |t e| ≤ E/16 ∨ (E = 4 ∧ |t e| ≤ 1)) → Split M t q

def Ends (p : ℝ) := ∀ t, flux n t = 1 → energy t ≤ 18 →
  ∀ a, Density M.w a → Period a t → p * count M.w M.W a 0 ≤ score M.w M.W a

variable {M} {t : Stream n} {q : Chance} {p b : ℝ}

theorem neutral (M : Ground n) (ht : flux n t = 0) (u : ℝ) : Period M.W (u • t) := by
  intro x
  simp [Ground.W,map_add,map_smul,ht]

theorem scaled {a : Stream n → ℝ} (h : Density M.w a) (v : ℝ) (hv : 0 ≤ v) :
    Density M.w (fun x => v*a x) ∧
    (∀ z, count M.w M.W (fun x => v*a x) z = v*count M.w M.W a z) := by
  refine ⟨⟨fun x => mul_nonneg hv (h.nn x),(h.total.mul_left v).congr fun x => by ring⟩,?_⟩
  intro z
  rw [count,count,massOf,massOf,← tsum_mul_left]
  exact tsum_congr fun x => by by_cases hz : M.W x = z <;> simp [slice,hz,mul_left_comm]

theorem split_null (M : Ground n) (q : Chance) : Split M 0 q := by
  intro d _ a ha _
  obtain ⟨hp,h₁⟩ := scaled ha _ (sub_nonneg.mpr q.hi)
  obtain ⟨hb,h₂⟩ := scaled ha _ q.lo
  refine ⟨_,_,hp,hb,h₁ 0,h₂ 0,by simp only [score,h₁,h₂]; ring,?_,?_⟩
  · intro s _ hs x
    rw [smul_zero,sub_zero] at hs
    exact congrArg ((1-q.prob) * ·) (hs x)
  intro s hs _ x
  exact congrArg (q.prob * ·) (hs x)

def LocalRatio (w : Stream n → ℝ) := ∀ (x s t : Stream n),
  (∀ e, s e = 0 ∨ t e = 0) → ∀ u : ℝ, w (x+s+u • t)*w x = w (x+u • t)*w (x+s)

theorem split_line (hr : LocalRatio M.w) (ht : flux n t = 0)
    (h : LineLaw M.w t b) (hb : 1-q.prob ≤ b*b) : Split M t q := by
  intro d _ a ha hper
  have hw := neutral M ht
  obtain ⟨v,hv,hc,hpass,hfail⟩ := frequency d h hper ha hw q.hi hb
  exact ⟨_,_,free_density d h hper ha hv,excess_density d h hper ha hv hc,
    hpass,hfail,total_score d h hper ha hw _,freed_period hper d v,
    fun s hs hst => excess_period d _ h (fun x => hr x s t hst) hs⟩

theorem split_smooth (hr : LocalRatio M.w) (ht : flux n t = 0)
    (h : Smooth M.w t b) (hb : 1-q.prob ≤ b*b) : Split M t q := by
  intro d _ a ha hper
  have hw := neutral M ht
  obtain ⟨v,hv,hc,hpass,hfail⟩ := tune d h hper ha hw q.hi hb
  exact ⟨_,_,freed_density d h hper ha hv,held_density d h hper ha hc,
    hpass,hfail,score_split d h hper ha hw _,freed_period hper d v,
    fun s hs hst => held_period d M.pos v hs (fun x => hr x s t hst)⟩

theorem end_smooth (h : ∀ t, energy t ≤ 18 → Smooth M.w t b) (hp : p ≤ 2*b) : Ends M p := by
  intro t ht he a ha hper
  have hw : ∀ x, M.W (x+t) = M.W x + 1 := by
    intro x
    rw [Ground.W,Ground.W,map_add,ht]
    ring
  exact (mul_le_mul_of_nonneg_right hp (count_nn M.pos ha M.W _)).trans
    (unit_winding ha (h _ he) hper hw)

end QXY.Rough
