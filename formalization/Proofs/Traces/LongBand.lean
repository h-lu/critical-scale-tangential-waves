module
public import Proofs.Traces.FinalCell

/-! Sup-norm continuity for long periods. In the centered angular cell
the representatives evaluate one uniformly continuous function. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Galerkin PeriodLaw Wrap Set Real

def LongGap (V : Line) (L d : ℝ) (u : Field) := ∀ (T : ℝ) (ht : 0 < T), L ≤ T →
  Second V T (tile ht L u) d

namespace EndTrial
variable {V : Line} {L d w k : ℝ} {u : Field} {c : Cells}
  (h : EndTrial V L d u)

include h in
lemma cropped : UniformContinuous (clip axial (L/2) u) := by
  have hs : HasCompactSupport (clip axial (L/2) u) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-9:ℝ) 9 ×ˢ Icc (-(L/2)) (L/2))) ?_
    intro p hp
    change clip axial (L/2) u p ≠ 0 at hp
    by_cases hb : |p.2| ≤ L/2
    · rw [clip,ite_eq_left (show axial p ≤ L/2 from hb)] at hp
      exact ⟨abs_le.mp (not_lt.mp fun hh => hp (h.support p hh)),abs_le.mp hb⟩
    exact (hp (ite_eq_right hb)).elim
  exact hs.uniformContinuous_of_continuous (h.seam.smooth_clip axial_cont).continuous

def angles (k : ℝ) : SupField := by
  classical
  exact if hx : 0 < k ∧ L ≤ tau/k then
    let ht := div_pos tau_pos hx.1
    let ht' := tile_smooth ht h.pos hx.2 h.dom.period h.seam
    BoundedContinuousFunction.ofNormedAddCommGroup
      (stretch k⁻¹ (tile ht L u)) (smooth_stretch ht' _).continuous (11/2)
      (fun p => by rw [Real.norm_eq_abs]; exact h.tile_size ht _ trivial)
  else 0

include h

lemma angles_eq (hk : 0 < k) (hL : L ≤ tau/k) :
    (h.angles k : Field) = stretch k⁻¹ (tile (div_pos tau_pos hk) L u) := by
  unfold angles
  rw [dite_eq_left (And.intro hk hL)]
  rfl

lemma center_eq (hk : 0 < k) (hL : L ≤ tau/k) (p : Pt) :
    h.angles k p = clip axial (L/2) u
      (p.1,k⁻¹*toIocMod tau_pos (-(tau/2)) p.2) := by
  have ht := div_pos tau_pos hk
  have hp : Period (h.angles k) tau := by
    rw [h.angles_eq hk hL]
    exact (periodic ht _).stretch (by ring)
  rw [← congr_period tau_pos hp p,extend,h.angles_eq hk hL,stretch_apply]
  apply tile_center ht h.pos hL h.dom.period
  rw [abs_mul,abs_of_pos (inv_pos.mpr hk)]
  exact (mul_le_mul_of_nonneg_left (center_point tau_pos _) (by positivity : 0 ≤ k⁻¹)).trans_eq
    (by ring)

lemma cont_angles (he : L = tau/w) : ContinuousOn h.angles (Ioc 0 w) := by
  have hl (x : ℝ) (hx : x ∈ Ioc 0 w) : L ≤ tau/x := by
    rw [he]
    exact div_le_div_of_nonneg_left tau_pos.le hx.1 hx.2
  intro x hx
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨η,hη,hm⟩ := Metric.uniformContinuous_iff.mp h.cropped (ε/2) (by positivity)
  have hh : ContinuousWithinAt (fun y => dist (y:ℝ)⁻¹ x⁻¹ * (tau/2)) (Ioc 0 w) x :=
    ((continuousWithinAt_id.inv₀ hx.1.ne').dist continuousWithinAt_const).mul
      continuousWithinAt_const
  filter_upwards [self_mem_nhdsWithin,hh.eventually (gt_mem_nhds
    (show dist x⁻¹ x⁻¹ * (tau/2) < η by simpa using hη))] with y hy hxy
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ ε/2)).mpr
    (fun p => ?_)) (by linarith)
  rw [h.center_eq hx.1 (hl _ hx),h.center_eq hy.1 (hl _ hy)]
  refine (hm ?_).le
  rw [Prod.dist_eq,dist_self,max_lt_iff]
  refine ⟨hη,?_⟩
  rw [Real.dist_eq,← sub_mul,abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (center_point tau_pos _) (abs_nonneg _))
    (by rwa [← Real.dist_eq])

omit h in
theorem band (hc : c.Lines) (g : EndTrial c.upper L d u) (he : L = tau/w)
    (hs : LongGap c.upper L d u) : Band c.upper (Ioc 0 w) d g.angles := by
  refine ⟨g.cont_angles he,fun t ht => ?_⟩
  have hl : L ≤ tau/t := he.le.trans (div_le_div_of_nonneg_left tau_pos.le ht.1 ht.2)
  rw [g.angles_eq ht.1 hl,stretch_comp,inv_mul_cancel₀ ht.1.ne',stretch_one]
  exact comparison hc g _ hl (hs _ _ hl)

end EndTrial
end Tangential.Certificate
