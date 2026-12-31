module
public import Proofs.PairLimit.MassBound

/-! One exponential cost for all pairs of bounded layers, including pairs equal on the domain. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight ForcedLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}

variable {D₀ : Field} {d C : ℝ}

open Wall ModeSize ModeDecay ModePeak
open _root_.Tangential.Geometry

lemma sequences (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (ht : g.SequenceBound A B H G) (hξ : GaussianCutoff ξ)
    (h₀ : c.μ / √c.v₀ < σ 0) (hw : Weights g c A H U σ T L) :
    ∀ᶠ n in atTop, ∀ y : ℝ, l2Norm g.Ω (diffs A H U G n) ≤ exp (price g L/H n) *
      mag (g.dataPair c ξ (H n) (diffs A H U G n) y) := by
  obtain ⟨Z,hZ,hz⟩ := layer_size hB hu
  obtain ⟨d,C,hd,hC,hv⟩ := ModeDecay.bounds hg hZ
  have hm : 0 < margin g 1 L := by
    have := hw.pos
    have := hg.length
    have := hg.tubular.1
    unfold margin
    positivity
  have hr := along hc hg hu hB hs ht hξ h₀ hw hd hC
  filter_upwards [hs.2,ht.2,hr,hs.1.eventually hz,hs.1.eventually (outer hg hd C hm)]
    with n hu' hv' hr' hz' ho
  have ht' := homogeneous hg hu'.1 hv'.1 A
  have hw' := average_walls (hv _ hu'.1.1 _ (hz' _ hu') 0 (by simp))
    (hv _ hv'.1.1 _ (hz' _ hv') 0 (by simp))
  exact mass hg hu'.1.1 ht'.smooth (fun hx =>
    hr' (trial hg hu'.1.1 ht' hx hw' (ho ht' hw')))

theorem uniform (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hξ : GaussianCutoff ξ) (hB : 0 < B) :
    ∃ C > 0, Small fun h => g.TwoSolutionBound c A ξ B C h := by
  obtain ⟨σ,h₀,L,hL,hw⟩ := ThreeModes.fixed hc hg
  refine ⟨price g L,price_pos hg hL,small_iff.mpr ?_⟩
  unfold TwoSolutionBound
  by_contra! hf
  obtain ⟨H,hH,hb⟩ := frequently_iff_seq_forall.mp hf
  choose U G hu' hv' hm using hb
  obtain ⟨T,hT⟩ := hw A H U
  have he := sequences hc hg hu hB (H:=H) (U:=U) (G:=G)
    ⟨hH,Eventually.of_forall hu'⟩ ⟨hH,Eventually.of_forall hv'⟩ hξ h₀ hT
  obtain ⟨n,hn⟩ := he.exists
  exact hm n hn

end Tangential.PairLimit
