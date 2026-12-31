module
public import Proofs.Crest.Form

/-! A primitive lower bound for the dilation pairing under the curvature constraint. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

def boundary (f k : Line) (r s : ℝ) := s*k s*f s/2 - r*deriv f s/4

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma cross_one : ∃ s, 0 < s ∧ f s = 1 := by
  have hh : 1 < f 0 := by
    linarith only [h.origin,h.fp_rate 0,div_pos (h.kp 0) (h.fp 0)]
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.fd.limit.eventually (gt_mem_nhds zero_lt_one))).exists
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hb.le h.fc.smooth.continuous.continuousOn
    (show (1:ℝ) ∈ Icc (f b) (f 0) from ⟨hb'.le,hh.le⟩)
  exact ⟨s,lt_of_le_of_ne hs.1 (fun h => hh.ne' (h.symm ▸ he)),he⟩

lemma lower_pair {b s : ℝ} (hb : 0 < b) (he : f b = 1) (hs : 0 ≤ s) :
    -(k b)*deriv (deriv f) s ≤ k s*(f s-1) := by
  have ha : AntitoneOn f (Ici 0) := by
    apply (strictAntiOn_of_deriv_neg (convex_Ici _) h.fc.smooth.continuous.continuousOn
      ?_).antitoneOn
    rw [interior_Ici]
    intro t ht
    rw [(h.fc.derivative t).deriv]
    exact neg_lt_zero.mpr (mul_pos (mem_Ioi.mp ht) (h.gp t))
  have hg : k b * (f s*(f s-1)) ≤ k s*(f s-1) := by
    rw [← mul_assoc]
    rcases le_total s b with hs'|hs'
    · have hh := h.ratio hs hb.le hs'
      rw [Pi.div_apply,Pi.div_apply,he,div_one,le_div_iff₀ (h.fp s)] at hh
      exact mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (he.symm.trans_le (ha hs hb.le hs')))
    have hh := h.ratio hb.le hs hs'
    rw [Pi.div_apply,Pi.div_apply,he,div_one,div_le_iff₀ (h.fp s)] at hh
    exact mul_le_mul_of_nonpos_right hh (sub_nonpos.mpr ((ha hb.le hs hs').trans_eq he))
  refine le_trans ?_ hg
  rw [neg_mul,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (h.kp b).le
  rw [h.ode]
  nlinarith only [mul_le_mul_of_nonneg_right (h.lines.V_min s) (h.fp s).le,h.kp s]

lemma boundary_deriv (r s : ℝ) : HasDerivAt (boundary f k r)
    ((k s*f s+s*deriv k s*f s+s*k s*deriv f s)/2 - r*deriv (deriv f) s/4) s := by
  refine (((((hasDerivAt_id' s).fun_mul (h.kc.diff s).hasDerivAt).fun_mul
    (h.fc.diff s).hasDerivAt).div_const 2).fun_sub
    (((deriv2 h.fc s).const_mul r).div_const 4)).congr_deriv ?_
  ring

lemma boundary_le {b s : ℝ} (hb : 0 < b) (he : f b = 1) (hs : 0 ≤ s) :
    deriv (boundary f k (k b)) s ≤ k s * dilation f s := by
  have hh := anti_deriv h.ratio hs ((h.kc.diff s).hasDerivAt.div
    (h.fc.diff s).hasDerivAt (h.fp s).ne')
  rw [div_le_iff₀ (sq_pos_of_pos (h.fp s)),zero_mul] at hh
  rw [(h.boundary_deriv _ _).deriv,dilation]
  linarith only [h.lower_pair hb he hs,mul_nonpos_of_nonneg_of_nonpos hs hh]

lemma boundary_limit (r : ℝ) : Tendsto (boundary f k r) atTop (𝓝 0) := by
  have ht : Tendsto (fun s => s*k s*f s) atTop (𝓝 0) :=
    NormalDecay.limit ((h.kd.mul_left NormalBound.fst).prod h.fd)
  unfold boundary
  simpa using! (ht.div_const 2).sub ((h.dd.limit.const_mul r).div_const 4)

end Law
end Tangential.Crest
