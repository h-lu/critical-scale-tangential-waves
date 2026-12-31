module
public import Proofs.RecoverSize.Drop

/-! Reference distance versus recovered action, with bounds in both directions. -/
@[expose] public noncomputable section
namespace Tangential.RecoverSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam WaveSpatial WaveSignal RecoverOrbit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

lemma observation_bound (hv : d.Valid h) (hu : ContinuousOn (deficit A h u) g.closed)
    (he : g.equal u ((waves d).u A h n I δ)) (x : ℝ) :
    |observed d true h I δ x| ≤ d.approx.DistanceToRef g A h u := by
  let f := deficit A h u
  have hw : g.equal f (corrected d h I δ) :=
    WaveDistinct.recover_equal (A:=A) hv.1 (by
      unfold f
      rw [Wall.recover_deficit hv.1]
      exact he)
  have hx := subset_closure (d.geo.mem x)
  have hc := (hu.sub (CapClose.ref_smooth hv).continuous.continuousOn).abs
  change |(corrected d h I δ - d.approx.ref h) (g.γ x)| ≤ _
  rw [Pi.sub_apply,← hw hx]
  exact le_csSup (d.geo.compact.image_of_continuousOn hc).bddAbove ⟨g.γ x,hx,rfl⟩

theorem upper (d : Built g c A I₀) (hp : 0 < P) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, ContinuousOn (deficit A h u) g.closed →
      ∀ n I δ, (waves d).Recovered g A I₀ P h u n I δ →
        I ≤ C * d.approx.DistanceToRef g A h u ^ 2 := by
  obtain ⟨b,hb,hd⟩ := decrease d hp
  refine ⟨2/b^2,by positivity,?_⟩
  filter_upwards [hd,d.valid] with h he hv u hu n I δ hr
  obtain ⟨x,y,hx⟩ := he n I hr.1.1 δ hr.1.2.1
  have ht := fun t => abs_le.mp (observation_bound hv hu hr.1.2.2 t)
  have hv' : b * √(2*I) ≤ 2*d.approx.DistanceToRef g A h u := by
    linarith only [hx,(ht x).2,(ht y).1]
  have hi := (Real.rpow_pos_of_pos hv.1 P).trans_le hr.1.1.2.1.1
  have hs := pow_le_pow_left₀ (by positivity) hv' 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hs
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hs]

theorem both (w : CapFinish.Selection d I₁ I₂ B) (hl : g.Localization c A)
    (hb : I₂ < I₀) (hr : I₂ < r) (hμ : 0 < μ) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, near w h u →
      h^μ ≤ d.approx.DistanceToRef g A h u →
      ∃ n I δ, (waves d).Recovered g A I₀ (2*μ+2) h u n I δ ∧ I < r ∧
        d.approx.DistanceToRef g A h u ^ 2 ≤ K*I ∧ I ≤ L*d.approx.DistanceToRef g A h u ^ 2 := by
  obtain ⟨C,hC,hg⟩ := RecoverPhysical.gate w hl
  obtain ⟨L,hL,hU⟩ := upper d (show 0 < 2*μ+2 by positivity)
  let P := 2*μ+1
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < P+1 := by positivity
  refine ⟨2*C,L,by positivity,hL,?_⟩
  filter_upwards [RecoverFit.on_section w hl hb hp _ hq,hg μ hμ,w.uniform,hU,CapField.upper_sol d,
    (Quantized.tendsto_power hq).eventually (gt_mem_nhds (sub_pos.mpr hr)),
    RecoverOrbit.scale 1 (half_pos one_pos) (lt_add_one P)] with h he hg hw hU ha ht hs u hu hd
  obtain ⟨hi,hI⟩ := hg u hu hd
  obtain ⟨n,I,δ,hδ,hb'⟩ := he u hu hi
  rw [show P+1 = 2*μ+2 by unfold P; ring] at hδ
  have hv : initial w h u < I₂ := (hw u hu).2 0
  have hx : h^(P+1) < r-I₂ := ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb'
  refine ⟨n,I,δ,hδ,by linarith only [hv,hx,h₂],hI.trans ?_,
    hU u ((hw u hu).1.smooth d.geo ha).continuousOn _ _ _ hδ⟩
  rw [mul_comm (2:ℝ) C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    change h^P ≤ initial w h u at hi
    linarith only [hi,h₁,hs]) hC.le

end Tangential.RecoverSize
