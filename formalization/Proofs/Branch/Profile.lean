module
public import Proofs.Branch.Normalize

/-! Exact normalization, parity and detuning of the physical profile. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter
open scoped Topology
variable {c : Cells} (b : Frame c c.LStar) (g : ℝ → H c.LStar)

def signedPoint (a : ℝ) := b.wavePoint g (c.normalizer*a)
def profile (a : ℝ) := b.angles (b.signedPoint g a)
def family (β : Line) (k : ℝ) := b.profile g (Real.sqrt (β k))

lemma profile_zero : b.profile g 0 = liftLine c.w₀ := by
  simp [profile,signedPoint,wavePoint,b.angles_line]

lemma ratio_iff (a k : ℝ) :
    (k/c.kStar)^2 = 1+(c.normalizer*a)*b.tune (g (c.normalizer*a)) ↔
      k^2 = c.a+a*b.detuning g a := by
  rw [div_pow,b.lines.kStar_sq,div_eq_iff b.lines.a_pos.ne',detuning]
  ring_nf

omit b g in
lemma normalized_limit (c : Cells) :
    Tendsto (fun a : ℝ => c.normalizer*a) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_id.const_mul c.normalizer :
    Tendsto (fun a : ℝ => c.normalizer*a) (𝓝 0) (𝓝 (c.normalizer*0)))

variable {b g} {d β : Line} {γ : ℝ} (hg : b.Branch g)
include hg

lemma Branch.point_analytic : AnalyticAt ℝ (b.signedPoint g) 0 := by
  have ha : AnalyticAt ℝ (fun a => c.normalizer*a) 0 := analyticAt_const.mul analyticAt_id
  exact analyticAt_const.add (ha.smul
    ((show AnalyticAt ℝ g (c.normalizer*0) by simpa using hg.analytic).comp ha))

lemma Branch.point_limit : Tendsto (b.signedPoint g) (𝓝 0) (𝓝 b.linePoint) := by
  simpa [signedPoint,wavePoint] using hg.point_analytic.continuousAt.tendsto

lemma Branch.profile_even : ∀ᶠ a in 𝓝 (0:ℝ), EvenZ (b.profile g a) := by
  filter_upwards [(normalized_limit c).eventually hg.reflect] with a ha
  rw [profile,b.angles_even,signedPoint,wavePoint,map_add,b.act_linePoint,map_smul,ha]

lemma Branch.profile_half : ∀ᶠ a in 𝓝 (0:ℝ),
    b.profile g (-a) = shift (b.profile g a) Real.pi := by
  filter_upwards [(normalized_limit c).eventually hg.half] with a ha
  rw [profile,profile,← b.angles_half,signedPoint,signedPoint,mul_neg,wavePoint,wavePoint,
    ha.1,neg_smul,smul_neg,neg_neg,map_add (b.act _),b.act_linePoint,map_smul (b.act _)]

lemma Branch.amplitude : ∀ᶠ a in 𝓝 (0:ℝ), c.amplitude (b.profile g a) = a := by
  filter_upwards [(normalized_limit c).eventually hg.root] with a ha
  rw [profile,signedPoint,wavePoint,b.angle_amplitude,map_smul,b.chart_phase ha (Or.inl rfl),
    ite_eq_left rfl,smul_eq_mul,mul_one,mul_comm,mul_div_cancel_right₀ _ b.lines.normalizer_pos.ne']

lemma Branch.nonzero : ∀ᶠ a in 𝓝 (0:ℝ), (b.B (b.signedPoint g a) : Field) ≠ 0 := by
  have hx := (b.at_point (0,0)).continuousAt.tendsto.comp hg.point_limit
  have hp : 0 < b.B b.linePoint (0,0) := by
    rw [b.linePoint_B]
    exact b.lines.positive_line.2.2 _
  filter_upwards [hx.eventually (lt_mem_nhds hp)] with a ha h
  exact ha.ne' (congrFun h _)

lemma Branch.profile_solves (h : b.Law g d γ) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ k : ℝ, 0 < k → k^2 = c.a+a^2*d (a^2) →
      AnglePDE c.upper (b.profile g a) k ∧ ∀ p, 0 < b.profile g a p := by
  filter_upwards [(normalized_limit c).eventually hg.solve,h.data,hg.nonzero] with a ha hd hn k hk he
  have hr := div_pos hk b.lines.kStar_pos
  have hu := b.lines.ratio_period hk
  have hx : b.equationMap (k/c.kStar) (b.signedPoint g a) = 0 :=
    ha _ ((b.ratio_iff g a k).mpr (by rw [he,hd,sq,mul_assoc]))
  have hp := b.physical_positive hr hu hx hn
  refine ⟨(b.angles_eqn hk _).mpr hx,fun p => ?_⟩
  have hh := hp.2.2 (stretchPt k⁻¹ p)
  rw [← b.angles_physical] at hh
  exact (show 0 < stretch k⁻¹ (stretch k (b.angles (b.signedPoint g a))) p from hh).trans_eq
    (congrFun (stretch_inv hk _) p)

theorem Branch.family_solutions (h : b.Law g d γ) (hb : Parameter c d γ β) :
    ∀ᶠ k in 𝓝[<] c.kStar,
      let a := Real.sqrt (β k)
      0 < k ∧ 0 < a ∧ a^2 = β k ∧ k^2 = c.a+a^2*d (a^2) ∧
      c.amplitude (b.family g β k) = a ∧ AnglePDE c.upper (b.family g β k) k ∧
      (∀ x, 0 < b.family g β k x) ∧ EvenZ (b.family g β k) := by
  have ht := hb.sqrt_tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((h.sign hb).and (hb.eqn.and (ht.eventually (hg.amplitude.and
      ((hg.profile_solves h).and hg.profile_even)))))] with k hk hs
  obtain ⟨⟨hp,hh⟩,he,ha,h',hev⟩ := hs
  have hpos := hh.mpr hk
  have hsq := Real.sq_sqrt hpos.le
  have he' : k^2 = c.a+Real.sqrt (β k)^2*d (Real.sqrt (β k)^2) := by rwa [hsq]
  exact ⟨hp,Real.sqrt_pos.mpr hpos,hsq,he',ha,(h' k hp he').1,(h' k hp he').2,hev⟩

end Tangential.Galerkin.Frame
