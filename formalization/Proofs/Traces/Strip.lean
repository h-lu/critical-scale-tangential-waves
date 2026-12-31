module
public import Proofs.Traces.Series
public import Proofs.Period.Domain

/-! From the normalized box to the physical strip. Truncation and
dilation are independent of the parameter polynomials. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Galerkin PeriodLaw Real Set Filter MeasureTheory
variable {f X Y : Field} {k T : ℝ} {V : Line}

lemma slab_mem (hc : Continuous f) (hz : ∀ p : Pt, 9 < |p.1| → f p = 0) (T : ℝ) :
    L2Cell (some T) f := by
  let S := Icc (-9:ℝ) 9 ×ˢ Icc (0:ℝ) T
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hi := (show Continuous (fun x => f x ^ 2) from hc.pow 2).continuousOn.integrableOn_compact
    (μ:=volume) hs
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    ((hi.integrable_indicator hs.measurableSet).integrableOn.congr ?_)
  filter_upwards [ae_restrict_mem (region_meas (some T))] with p hp
  by_cases h : p ∈ S
  · exact indicator_of_mem h _
  have h₀ : 9 < |p.1| := lt_of_not_ge (fun h' => h ⟨abs_le.mp h',hp.1.le,hp.2.le⟩)
  rw [indicator_of_notMem h,hz p h₀]
  norm_num

def seed (f : Field) := affineX (clip (fun p => |p.1|) 1 f) (1/9) 0
def physical (k : ℝ) (f : Field) := stretch k (seed f)

lemma seed_apply (f : Field) (p : Pt) :
    seed f p = if |p.1| ≤ 9 then f (p.1/9,p.2) else 0 := by
  simp only [seed,affineX,clip,add_zero,one_div,inv_mul_eq_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<9),div_le_iff₀ (by norm_num : (0:ℝ)<9),one_mul]

lemma physical_apply (k : ℝ) (f : Field) (p : Pt) :
    physical k f p = if |p.1| ≤ 9 then f (p.1/9,k*p.2) else 0 :=
  seed_apply f (p.1,k*p.2)

lemma physical_zero (k : ℝ) (f : Field) (p : Pt) (hp : 9 < |p.1|) : physical k f p = 0 := by
  rw [physical_apply,ite_eq_right hp.not_ge]

structure CutModes (f X Y : Field) : Prop extends Modes f X Y where
  trace : Vanishes (fun p => |p.1|) 1 f

namespace CutModes
variable (h : CutModes f X Y)
include h

lemma regular (k : ℝ) : ContDiff ℝ 2 (physical k f) :=
  smooth_stretch (smooth_affineX (h.trace.smooth_clip continuous_fst.abs) _ _) _

lemma xx_phys (k : ℝ) : dx (dx (physical k f)) = (-π^2/81) • physical k X := by
  have hc := h.trace.smooth_clip continuous_fst.abs
  rw [physical,dx_stretch,dx_stretch,seed,dx_affineX (hc.differentiable (by decide)),
    dx_smul,dx_affineX (diff_dx hc),h.trace.xx continuous_fst.abs,h.xx]
  ext p
  simp only [stretch_apply,affineX,Pi.smul_apply,smul_eq_mul,physical,seed,clip]
  split <;> ring

lemma yy_phys (k : ℝ) : dy (dy (physical k f)) = (-k^2) • physical k Y := by
  rw [physical,ddy_stretch,seed,dy_affineX,dy_affineX,h.trace.yy continuous_fst.abs,h.yy]
  ext p
  simp only [stretch_apply,affineX,Pi.smul_apply,smul_eq_mul,physical,seed,clip,Pi.neg_apply]
  split <;> ring

lemma seed_per : Period (seed f) tau := by
  ext p
  simp only [shift,seed_apply]
  split
  · exact congrFun h.per (p.1/9,p.2)
  rfl

lemma dom (hV : IsUpper V) (he : k*T = tau) : Domain V T (physical k f) := by
  have hc := h.regular k
  refine ⟨hc,h.seed_per.stretch he,slab_mem hc.continuous (physical_zero k f) T,
    slab_mem ?_ ?_ T,fun s z => ?_,fun s z => ?_⟩
  · exact (cont_lap hc).neg.add (((hV.continuous.comp continuous_fst).mul
      hc.continuous).const_smul (2:ℝ))
  · intro p hp
    simp only [A,lap,h.xx_phys,h.yy_phys,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.mul_apply,
      physical_zero _ _ p hp,smul_zero,mul_zero,neg_zero,add_zero]
  · simp only [physical_apply,abs_neg,neg_div,h.normal (s/9) (k*z)]
  simp only [physical_apply,mul_neg,h.axial (s/9) (k*z)]

end CutModes
end Tangential.Certificate
