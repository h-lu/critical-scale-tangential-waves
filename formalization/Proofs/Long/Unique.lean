module
public import Proofs.Long.Estimate

/-! Uniqueness of long waves and their exponentially accurate
approximation on the entire centered period. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells}

namespace Cells.Lines
variable (hc : c.Lines) (hq : c.PulseStatement)
include hc

lemma above_star (T) (ht : T ∈ Ioi c.LStar) : ∃ W, Wave c.upper W T := by
  obtain ⟨W,_,hw⟩ := hc.variational_wave hc.rank_bounds ht
  exact ⟨W,hw⟩

include hq
lemma long_unique :
    ∀ᶠ T in atTop, ∃! W, Wave c.upper W T := by
  filter_upwards [hc.periodic_zero hq,eventually_gt_atTop c.LStar] with T h ht
  obtain ⟨W,hw⟩ := hc.above_star _ ht
  refine ⟨W,hw,fun Y hy => sub_eq_zero.mp (h Y W (Y-W)
    (WaveEnd.chord_field (.inl hy) (.inl hw) hq)
    ((hy.1.normal_decay hc.isUpper).sub (hw.1.normal_decay hc.isUpper)) ?_)⟩
  ext x
  exact congrArg₂ (· - ·) (congrFun hy.2.2.1 x) (congrFun hw.2.2.1 x)

theorem long_approx :
    ∃ A b R : ℝ, 0 < A ∧ 0 < b ∧ c.LStar < R ∧ ∀ L : ℝ, R ≤ L →
      (∃! W, Wave c.upper W L) ∧ ∀ W, Wave c.upper W L →
        ∀ s z : ℝ, |z| ≤ L/2 → |W (s,z)-c.Q (s,z)| ≤ A * Real.exp (-b*L) := by
  obtain ⟨C,d,hC,hd,ht⟩ := hc.end_estimate hq
  have h : ∀ᶠ T in atTop, c.LStar < T ∧ (∃! W, Wave c.upper W T) ∧
      ∀ W, Wave c.upper W T → Uniform (window T) (W-c.Q) (2*C * Real.exp (-(d/2)*T)) := by
    filter_upwards [ht,hc.window_control hq,hc.long_unique hq,eventually_gt_atTop c.LStar]
      with T he hn hu hT
    refine ⟨hT,hu,fun W hw => hn W c.Q _ (WaveEnd.chord_field (.inl hw) (.inr rfl) hq)
      ((hw.1.normal_decay hc.isUpper).sub
        (((hq.2.1 _).mpr rfl).1.1.normal_decay hc.isUpper)) _ (by positivity) (.inl ?_)⟩
    intro p hp
    have h1 := he W (.inl hw) p hp.le
    have h2 := he c.Q (.inr rfl) p hp.le
    refine (abs_sub ..).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [hp,show -d * (T/2) = -(d/2)*T by ring]
    ring
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  exact ⟨2*C,d/2,R,by positivity,by positivity,(hR R le_rfl).1,fun L hL =>
    ⟨(hR L hL).2.1,fun _ hw s z hz => (hR L hL).2.2 _ hw (s,z) hz⟩⟩

end Cells.Lines
end Tangential
