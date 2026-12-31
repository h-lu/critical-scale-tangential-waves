module
public import Proofs.GrowthGap.Region

/-! Pass fibre bounds to a cut field in the weak form domain. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap

variable {c : Cells} {d z : ℝ} {W R f : Field} {v : Jet} {q : Line}

lemma fibers (hf : ContDiff ℝ ∞ f) (hv : CellForm none (jet f)) :
    ∀ᵐ z : ℝ, LineDomain univ (fiber (jet f) z) := by
  have hx := hv.2.1.1.2.1
  have hm := hv.2.1.2
  rw [Tangential.region,Measure.restrict_univ] at hx
  rw [Tangential.region,integrableOn_univ] at hm
  filter_upwards [Inertia.plane_slices hv,hx.aestronglyMeasurable.prodMk_right,
    hx.integrable_sq.prod_left_ae,hm.prod_left_ae] with z hz hc hi hh
  simp only [LineDomain,Measure.restrict_univ,integrableOn_univ]
  refine ⟨hz,(memLp_two_iff_integrable_sq hc).mpr hi,hh,fun φ hφ hs _ => ?_⟩
  have h₁ : Continuous (fun x => f (x,z)) :=
    hf.continuous.comp (continuous_id'.prodMk continuous_const)
  have h₂ : Continuous (fun x => dx f (x,z)) :=
    (dx_smooth hf).continuous.comp (continuous_id'.prodMk continuous_const)
  have ha := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=fun x => f (x,z)) (u':=fun x => dx f (x,z))
    (fun x _ => slice_x (hf.differentiable (by simp)) (x,z))
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
    ((h₁.mul (hφ.continuous_deriv (by simp))).integrable_of_hasCompactSupport hs.deriv.mul_left)
    ((h₂.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((h₁.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
  simp only [fiber,jet]
  rw [ha,neg_neg]

lemma penalty_int (hm : compactLine (proj (dy R) f)) :
    Integrable (fun z => proj (dy R) f z^2) :=
  (hm.1.continuous.memLp_of_hasCompactSupport hm.2 (p:=2)).integrable_sq

lemma integrate (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hf : Regular f) (ho : ∀ z, proj R f z = 0) (hm : ContDiff ℝ ∞ (proj (dy R) f))
    (hq : compactLine q) (hs : ∀ z, q z ≠ 0 → Remote c W R d z) :
    d * sqMass univ (transverse q*f) + 4*penalty R (transverse q*f) ≤
      frozenQ c W (jet (transverse q*f)) := by
  let v := jet (transverse q*f)
  have hv : CellForm none v := hf.cut hq
  have hi := plane_int hc hw hv
  have hp := penalty_int (moment_cut hm hq)
  have ht : Integrable (fun z => size v.1 z^2) := by
    simp only [size_sq]
    exact (GrowingSmooth.cut_mem hf.val hq).integrable_sq.integral_prod_right
  have hx : sqMass univ v.1 = ∫ z, size v.1 z^2 := by
    simp only [sqMass,Measure.restrict_univ,size_sq]
    exact integral_prod_symm _ (GrowingSmooth.cut_mem hf.val hq).integrable_sq
  change d * sqMass univ v.1 + 4*penalty R v.1 ≤ frozenQ c W v
  rw [hx,penalty,← integral_const_mul,← integral_const_mul,plane_E]
  erw [← integral_add (ht.const_mul d) (hp.const_mul 4),integral_prod_symm _ hi]
  refine integral_mono_ae ((ht.const_mul d).add (hp.const_mul 4)) hi.integral_prod_right ?_
  have hreg := (show ContDiff ℝ ∞ (transverse q) from hq.1.comp contDiff_snd).mul hf.smooth
  filter_upwards [fibers hreg hv,hi.prod_left_ae,ortho_cut ho q] with z hz hk hz'
  by_cases h0 : q z ≠ 0
  · exact hs z h0 v hz hz' hk
  have hg (s) : v.1 (s,z) = 0 := by simp [v,jet,transverse,not_ne_iff.mp h0]
  change d * size v.1 z^2 + 4 * proj (dy R) v.1 z^2 ≤ _
  simp only [size_sq,proj,hg,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,integral_zero,
    mul_zero,add_zero]
  apply integral_nonneg
  intro s
  change 0 ≤ E _ v (s,z)
  simp only [E,hg,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
  positivity

end Tangential.GrowthGap

