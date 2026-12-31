module
public import Proofs.StressPath.Long

/-! Invert the analytic flux of the small branch. This gives the
frequency as an analytic function of action across zero. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Set Galerkin
open scoped Topology
variable {c : Cells} {K : Line} {W : Field} {k : ℝ}

lemma Core.stretched_mass (h : Core tau W) (hk : 0 < k) :
    sqMass (slab (tau/k)) (dy (Tangential.stretch k W)) = k * sqMass (slab tau) (dy W) := by
  change sqMass (region (some (tau/k))) _ = k * sqMass (region (some tau)) _
  rw [← pair_self,← pair_self,dy_stretch,pair_smul,pair_smul_right,
    pair_stretch h.second.l2 h.second.l2 hk (mul_div_cancel₀ _ hk.ne'),mul_inv_cancel_left₀ hk.ne']

lemma analytic_down {f : Line} {x : ℝ} (ha : AnalyticAt ℝ f x) (hd : deriv f x < 0) :
    Tendsto f (𝓝[>] x) (𝓝[<] f x) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  have he := (hasDerivAt_iff_tendsto_slope_left_right.mp ha.differentiableAt.hasDerivAt).2
  filter_upwards [he.eventually (gt_mem_nhds hd),self_mem_nhdsWithin] with t ht hp
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hp),zero_mul,sub_neg] at ht
  exact ht

structure SmallAction (c : Cells) (K : Line) : Prop where
  analytic : AnalyticAt ℝ K 0
  value : K 0 = c.kStar
  slope : deriv K 0 < 0
  waves : ∀ᶠ j in 𝓝[>] (0:ℝ), 0 < K j ∧
    ∃ W, Wave c.upper W (tau/K j) ∧ sqMass (slab (tau/K j)) (dy W)/tau = j

lemma SmallAction.limit (h : SmallAction c K) : Tendsto K (𝓝[>] 0) (𝓝[<] c.kStar) := by
  rw [← h.value]
  exact analytic_down h.analytic h.slope

namespace Galerkin.Frame
variable {b : Frame c c.LStar} {g : ℝ → H c.LStar} {d β : Line} {γ : ℝ}

lemma Branch.action (hg : b.Branch g) (h : b.Law g d γ) (hb : Parameter c d γ β) :
    ∃ K : Line, SmallAction c K ∧
      ∀ᶠ j in 𝓝[>] (0:ℝ),
        Wave c.upper (stretch (K j) (b.family g β (K j))) (tau/K j) ∧
        sqMass (slab (tau/K j)) (dy (stretch (K j) (b.family g β (K j))))/tau = j := by
  obtain ⟨J,hJ,h0,hd,he⟩ := hg.flux_extension h hb
  have hn := div_neg_of_neg_of_pos (neg_neg_of_pos b.lines.a_pos) h.pos
  obtain ⟨K,hK,hv,hs,hr,_⟩ := analytic_line_inverse hJ hd h0 hn.ne
  have hneg : deriv K 0 < 0 := hs.deriv.trans_lt (inv_lt_zero.mpr hn)
  have ht := analytic_down hK hneg
  rw [hv] at ht
  have he' := he.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self)
  have hw : ∀ᶠ j in 𝓝[>] (0:ℝ), 0 < K j ∧
      Wave c.upper (stretch (K j) (b.family g β (K j))) (tau/K j) ∧
      sqMass (slab (tau/K j)) (dy (stretch (K j) (b.family g β (K j))))/tau = j := by
    filter_upwards [ht.eventually (hg.physical_family h b.lines.rank_bounds hb),
      ht.eventually (hg.family_solutions h hb),ht.eventually he',
      hr.filter_mono nhdsWithin_le_nhds] with j hw ha he' hr'
    refine ⟨ha.1,hw.1,?_⟩
    rw [(ha.2.2.2.2.2.1.core b.lines ha.1).stretched_mass ha.1,he',hr']
  exact ⟨K,⟨hK,hv,hneg,hw.mono fun _ h => ⟨h.1,_,h.2⟩⟩,hw.mono fun _ h => h.2⟩

end Galerkin.Frame

theorem Cells.Lines.small_action (hc : c.Lines) : ∃ K : Line, SmallAction c K := by
  obtain ⟨b⟩ := frame hc hc.LStar_pos
  obtain ⟨g,hg⟩ := b.branch_exists
  obtain ⟨p,q,hp,hq,h0,h1⟩ := hc.cubic_bound
  obtain ⟨d,hd⟩ := hg.law hp hq (h0.trans_le h1)
  obtain ⟨β,hb⟩ := hd.parameter
  obtain ⟨K,hk,_⟩ := hg.action hd hb
  exact ⟨K,hk⟩

end Tangential
