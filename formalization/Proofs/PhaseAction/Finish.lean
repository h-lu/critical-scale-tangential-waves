module
public import Proofs.PhaseAction.Estimate
public import Proofs.PhaseDefect.Equation

/-! Smooth extension of the physical flux and both flat estimates in the approximate equation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseAction
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseBuild PhaseUpper PhaseBound PhaseAverage PhaseInterior

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t r : ℝ} {q v : KPoint} {p : Point} {U : Set Point} {K : Speed}
  {H : ℝ → Speed} {n m : ℕ}

open PhaseScalar

lemma represent {f : Point → ℝ} (ho : IsOpen U) (hs : PhaseOrbit.Stable U) (hf : Basic U f) :
    ∃ K : Speed, Smooth U K ∧ ∀ p ∈ U, K (toSpeed p) = f p := by
  obtain ⟨G,hG⟩ := hf.descent ho
  refine ⟨G ∘ permute,fun p hp => ?_,fun _ hp => hf.value hG hp⟩
  have hr : ContDiffAt ℝ ∞ G (PhaseScalar.level p,base p) := by
    rcases (level_nonneg p).eq_or_lt with he | he
    · rw [← he]
      apply hG.center
      have hh : place (base p) 0 = p := by rw [← level_zero.mp he.symm]; rfl
      exact show place (base p) 0 ∈ U by rwa [hh]
    apply hG.positive he
    have hi : line (√(2*PhaseScalar.level p),base p) ∈ U := by
      rw [line_polar,polar_section]
      exact hs _ hp _
    exact (hf.smooth _ hi).comp _ line_smooth.contDiffAt
  exact hr.comp (toSpeed p) (show ContDiffAt ℝ ∞ permute _ by unfold permute; fun_prop)

variable (d : Built g c A I)

lemma extension : ∃ J : ℝ → Speed, ∀ t, d.Valid t →
    Smooth (PhaseInterior.patch g c) (J t) ∧
    ∀ p ∈ PhaseInterior.patch g c, J t (toSpeed p) = PhaseFlux.cart d t p := by
  suffices hs : ∀ t, ∃ K : Speed, d.Valid t →
      Smooth (PhaseInterior.patch g c) K ∧
      ∀ p ∈ PhaseInterior.patch g c, K (toSpeed p) = PhaseFlux.cart d t p by
    choose J hJ using hs
    exact ⟨J,hJ⟩
  intro t
  by_cases ht : d.Valid t
  · obtain ⟨K,hK⟩ := represent (opened d.geo c) (stable_patch g c) (PhaseFlux.basic d ht)
    exact ⟨K,fun _ => hK⟩
  exact ⟨0,fun h => (ht h).elim⟩

theorem approximate : d.approx.ApproximatePDE g c A I := by
  obtain ⟨J,hJ⟩ := extension d
  refine ⟨fun m b _ => PhaseDefect.residual d m b,J,Wall.small_iff.mpr ?_,?_⟩
  · filter_upwards [d.valid] with t ht q hq
    have hp := zone_patch d (in_disk hq)
    have hr := (hJ _ ht).1 _ hp
    have he := (hJ _ ht).2 _ hp
    rw [to_at hq.2.1] at hr he
    exact ⟨hr,he.trans (PhaseFlux.flux d q t)⟩
  apply flat_bounded (D:=PhaseWindow.actions I) (f:=fun t q => J t q - q.2.2)
  intro n
  apply estimates d
  · filter_upwards [d.valid] with t ht p hp
    exact ((hJ _ ht).1 p hp).sub (by fun_prop)
  refine (PhaseFlux.cartesian d n).congr ?_
  filter_upwards [d.valid] with t ht p hp
  filter_upwards [(opened d.geo c).mem_nhds (zone_patch d hp)] with y hy
  exact congrArg (· - PhaseScalar.level y) ((hJ _ ht).2 _ hy).symm

end Tangential.PhaseAction
