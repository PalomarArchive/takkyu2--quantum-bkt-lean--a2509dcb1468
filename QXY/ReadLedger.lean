module

public import QXY.Ledger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extract the six arithmetical claims encoded by a single row of the certificate. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Rough
namespace Sheet
variable (L : Sheet)

structure Row (j : ℕ) : Prop where
  upper : L.ceilAt j * L.bot j 14 ≤ L.top j 14 * L.bulk j
  lower : j ≤ 42 → (L.quality-1)*(L.top j 14 + L.t^(j+28)) * L.bulk j ≤
     L.quality * L.floorAt j * L.bot j 14
  last : 48 ≤ j → L.ceilAt j * (j.factorial*L.d^j) ≤ L.t^j * L.bulk j
  weight : j ≤ 36 → 10000 * ((tally j L.weak+L.weak.length) * L.second j) ≤
    L.peak * (tally j L.strong * L.first j)
  start : j = 0 →
    4*(tally 1 L.strong + L.strong.length)^2 ≤ 5*(tally 0 L.strong * radix)^2
  step : 0 < j → j ≤ 36 →
    4 * (tally (j+1) L.strong + L.strong.length) * (tally j.pred L.strong + L.strong.length)
      ≤ 5 * (tally j L.strong)^2

theorem read {j : ℕ} (h : L.row j = true) : L.Row j := by
  simp only [row,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
  refine ⟨ha,fun h => hb.resolve_left h.not_gt,fun h => hc.resolve_left h.not_gt,
    fun h => hd.resolve_left h.not_gt,?_,?_⟩
  · intro h
    subst j
    simpa using he
  intro h hh
  simpa only [h.ne',ite_false,decide_eq_true_eq] using he.resolve_left hh.not_gt

end Sheet

end QXY.Pulse
