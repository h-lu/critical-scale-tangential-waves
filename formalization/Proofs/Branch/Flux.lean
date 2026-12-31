module
public import Proofs.Branch.Expansion

/-! The angular kinetic integral factors through the analytic
squared-amplitude parameter. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter Set
open scoped Topology RealInnerProductSpace
variable {c : Cells} (b : Frame c c.LStar)

def kinetic (x : H c.LStar) := ⟪b.R x,b.angularOp x⟫

lemma kinetic_analytic (x : H c.LStar) : AnalyticAt ℝ b.kinetic x := by
  let u : H c.LStar →L[ℝ] H c.LStar →L[ℝ] ℝ := innerSL ℝ
  exact (u.analyticAt_bilinear _).comp (f:=fun y => (b.R y,b.angularOp y))
    ((b.R.analyticAt x).prod (b.angularOp.analyticAt x))

lemma kinetic_tone : b.kinetic (b.tone 1) = c.a := by
  rw [kinetic,b.R_tone,b.K_tone (Or.inl rfl),real_inner_smul_right]
  change c.a * b.modeFunc 1 (b.modeVec 1) = c.a
  rw [b.mode_pair,ite_eq_left rfl,mul_one]

lemma angular_mass {x : H c.LStar} (hx : Core tau (b.angles x)) :
    sqMass (slab tau) (dy (b.angles x)) = c.kStar⁻¹ * b.kinetic x := by
  have hc := (b.angles_core _).mp hx
  have he : b.kinetic x = pair (some c.LStar) (dy (b.B x)) (dy (b.B x)) := by
    rw [kinetic,← k_pair b.pos hc hc]
    have hh := b.angularOp_input ⟨_,hc⟩
    rw [b.represented hc] at hh
    rw [hh,pair_of_ae (b.R_ae _) (D.ae _)]
  change sqMass (region (some tau)) _ = _
  rw [← pair_self,he,angles_eq,dy_stretch,pair_smul,pair_smul_right,
    pair_stretch hc.second.l2 hc.second.l2 (inv_pos.mpr b.lines.kStar_pos)
      (Cells.Lines.critical_rescale c),inv_inv,inv_mul_cancel_left₀ b.lines.kStar_pos.ne']

lemma normalized_mass (g : ℝ → H c.LStar) (a : ℝ) (hx : Core tau (b.profile g a)) :
    sqMass (slab tau) (dy (b.profile g a)) / tau =
      a^2 * (b.kinetic (g (c.normalizer*a)) / (2*c.a)) := by
  have he (z : H c.LStar) (t : ℝ) :
      b.kinetic (b.linePoint+t • z) = t^2 * b.kinetic z := by
    rw [kinetic,map_add,map_add,map_smul,map_smul,b.linePoint_K,zero_add,inner_add_left,
      real_inner_smul_right,← b.angular_green,b.linePoint_K,inner_zero_left,kinetic,
      real_inner_smul_left,real_inner_smul_right]
    ring
  rw [profile,b.angular_mass hx,signedPoint,wavePoint,he,mul_pow,b.lines.normalizer_sq,
    Cells.LStar,← b.lines.kStar_sq]
  have := b.lines.kStar_pos
  have := tau_pos
  field_simp

variable {b} {g : ℝ → H c.LStar} {β d : Line} {γ : ℝ} (hg : b.Branch g)
include hg

theorem Branch.mass_factor : ∃ u : Line, AnalyticAt ℝ u 0 ∧ u 0 = 1/2 ∧
    ∀ᶠ a in 𝓝 (0:ℝ), Core tau (b.profile g a) →
       sqMass (slab tau) (dy (b.profile g a)) / tau = a^2 * u (a^2) := by
  let v := fun a => b.kinetic (g (c.normalizer*a)) / (2*c.a)
  have hv : AnalyticAt ℝ v 0 := by
    have ht : AnalyticAt ℝ (fun a => g (c.normalizer*a)) 0 :=
      (show AnalyticAt ℝ g (c.normalizer*0) by simpa using hg.analytic).comp
        (f:=fun a => c.normalizer*a) (analyticAt_const.mul analyticAt_id)
    exact ((b.kinetic_analytic _).comp ht).div_const
  have hsym : ∀ᶠ a in 𝓝 (0:ℝ), v (-a) = v a := by
    filter_upwards [(normalized_limit c).eventually hg.half] with a ha
    unfold v kinetic
    rw [mul_neg,ha.1,map_neg,map_neg,b.act_R,b.act_angular,inner_neg_left,inner_neg_right,
      neg_neg,b.act_inner]
  obtain ⟨u,hu,he⟩ := analytic_even_square hv hsym
  refine ⟨u,hu,?_,?_⟩
  · have h0 := he.self_of_nhds
    simp only [v,mul_zero,hg.value,b.kinetic_tone,zero_pow (by decide : 2 ≠ 0)] at h0
    have := b.lines.a_pos
    rw [← h0]
    field_simp
  filter_upwards [he] with a ha hc
  rw [b.normalized_mass g a hc,← ha]

theorem Branch.flux_extension (h : b.Law g d γ) (hb : Parameter c d γ β) :
    ∃ j : Line, AnalyticAt ℝ j c.kStar ∧ j c.kStar = 0 ∧ HasDerivAt j (-c.a/γ) c.kStar ∧
      ∀ᶠ k in 𝓝[≤] c.kStar, k * sqMass (slab tau) (dy (b.family g β k)) / tau = j k := by
  obtain ⟨u,hu,h0,he⟩ := hg.mass_factor
  let v := fun k => k * u (β k)
  have hv : AnalyticAt ℝ v c.kStar := analyticAt_id.mul
    ((show AnalyticAt ℝ u (β c.kStar) by rwa [hb.zero]).comp hb.analytic)
  refine ⟨fun k => β k * v k,hb.analytic.mul hv,by simp [hb.zero],?_,?_⟩
  · convert hb.slope.fun_mul hv.differentiableAt.hasDerivAt using 1
    simp only [v,hb.zero,h0,zero_mul,add_zero,← b.lines.kStar_sq]
    ring
  rw [← Set.insert_Iio,nhdsWithin_insert,eventually_sup]
  constructor
  · rw [eventually_pure]
    simp [hb.zero,family,b.profile_zero,sqMass]
  filter_upwards [hg.family_solutions h hb,
    (hb.sqrt_tendsto.mono_left nhdsWithin_le_nhds).eventually he] with k hk hu'
  have hh := hu' (hk.2.2.2.2.2.1.core b.lines hk.1)
  rw [family,mul_div_assoc,hh,hk.2.2.1]
  unfold v
  ring

theorem Branch.flux (h : b.Law g d γ) (hb : Parameter c d γ β) :
    let j := fun k => k * sqMass (slab tau) (dy (b.family g β k)) / tau
    j c.kStar = 0 ∧ HasDerivWithinAt j (-c.a/γ) (Iic c.kStar) c.kStar := by
  obtain ⟨j,_,h0,hd,he⟩ := hg.flux_extension h hb
  have hz := he.self_of_nhdsWithin (mem_Iic.mpr le_rfl)
  exact ⟨hz.trans h0,hd.hasDerivWithinAt.congr_of_eventuallyEq he hz⟩

end Tangential.Galerkin.Frame
