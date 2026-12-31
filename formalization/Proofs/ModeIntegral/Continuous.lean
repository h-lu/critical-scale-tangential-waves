module
public import Proofs.ModeIntegral.Slope

/-! The limits of the projected derivatives are the actual derivatives of the limiting moments. -/
@[expose] public noncomputable section
namespace Tangential.ModeIntegral
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeBounds ModeChart ModeWindow ModeCompact ModeScale
open Wall.Blowup Deformation

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {u v : Field} {B M D L : ℝ} {b : ModePeak.Bounds L}

variable (hH : Tendsto H atTop (𝓝[>] 0))
include hH

lemma Test.continuous (e : Test ρ H F f) (b : Background ρ H U u) :
    Continuous (proj f u) := by
  obtain ⟨a,M,ha,hM,he⟩ := e.limit_bound
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C,hC,hb⟩ := b.strip hH (|t|+1)
  refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ => (C*M)*exp (-a*|s|))
    (Eventually.of_forall (fun z => (e.int b hH z).aestronglyMeasurable)) ?_
    ((exp_abs_int ha).const_mul _) (Eventually.of_forall fun s =>
      ((b.cont.mul e.cont).comp (continuous_const.prodMk continuous_id)).tendsto t)
  filter_upwards [continuous_abs.continuousAt (x:=t) (ge_mem_nhds (lt_add_one _))] with z hz
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_mul,mul_assoc]
  exact mul_le_mul (hb (s,z) hz) (he (s,z)) (abs_nonneg _) hC.le

lemma Edge.hasDeriv (e : Edge ρ H F f) (b : Ambient ρ H U u) (t : ℝ) :
    HasDerivAt (proj f u) (slope f u t) t := by
  let I := {z : ℝ | |z| ≤ |t|+1}
  have hi : I ∈ 𝓝 t := continuous_abs.continuousAt (ge_mem_nhds (lt_add_one _))
  obtain ⟨a,M,ha,hM,he⟩ := e.limit_bound
  obtain ⟨d,N,hd,hN,he'⟩ := e.tangent.limit_bound
  obtain ⟨C,hC,hb⟩ := b.strip hH (|t|+1)
  obtain ⟨D,hD,hb'⟩ := b.tangent.strip hH (|t|+1)
  have h₁ := e.int b.tangent hH t
  have h₂ := e.tangent.int b.toBackground hH t
  have h₃ := ((exp_abs_int ha).const_mul (D*M)).add ((exp_abs_int hd).const_mul (C*N))
  have ht := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z s => u (s,z)*f (s,z))
    (F':=fun z s => dy u (s,z)*f (s,z) + u (s,z)*dy f (s,z)) hi
    (Eventually.of_forall fun z => (e.int b.toBackground hH z).aestronglyMeasurable)
    (e.int b.toBackground hH t) (h₁.add h₂).aestronglyMeasurable
    (Eventually.of_forall fun s z hz => by
      rw [Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      simp only [abs_mul,Pi.add_apply,mul_assoc]
      exact add_le_add
        (mul_le_mul (hb' (s,z) hz) (he (s,z)) (abs_nonneg _) hD.le)
        (mul_le_mul (hb (s,z) hz) (he' (s,z)) (abs_nonneg _) hC.le)) h₃
    (Eventually.of_forall fun s z _ =>
      (slice_y (b.regular.differentiable (by simp)) (s,z)).mul
        (slice_y (e.regular.differentiable (by simp)) (s,z)))
  rw [slope,proj,proj,← integral_add h₁ h₂]
  exact ht.2

lemma Edge.regular_proj (e : Edge ρ H F f) (b : Ambient ρ H U u) :
    ContDiff ℝ 1 (proj f u) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (e.hasDeriv hH b t).differentiableAt,?_⟩
  rw [show deriv (proj f u) = slope f u from funext fun t => (e.hasDeriv hH b t).deriv]
  exact (e.continuous hH b.tangent).add (e.tangent.continuous hH b.toBackground)

end Tangential.ModeIntegral
