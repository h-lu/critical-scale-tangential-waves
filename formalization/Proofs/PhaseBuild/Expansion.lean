module
public import Proofs.PhaseBuild.Choose

/-! The weighted asymptotic expansions, with the exact undeformed endpoint and sine gauge. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBuild
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseUpper PhasePath PhaseSum PhaseSeries

variable {g : Geometry} {c : Cells} {A F : ℝ → Field} {P : Line}
  {I₀ ρ y s t I a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}

namespace Built
variable (d : Built g c A I₀)

lemma speed_error (n m : ℕ) :
    Estimate fun C t => ∀ q ∈ kRange I₀, ‖iteratedFDeriv ℝ m (fun z => d.K t z -
      ∑ i ∈ Finset.range (n+1), t^i * d.coeff.K i z) q‖ ≤ C*t^(n+1) := by
  obtain ⟨C,hC,hb⟩ := d.speed.remainder (n+1) m one_pos
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  simpa [K] using hb

lemma profile_error (n m : ℕ) (ha : 0 < a) :
    Estimate fun C t => ∀ x ∈ wRange I₀,
      exp (a*|x.2.2.1|) * ‖iteratedFDeriv ℝ m (fun z => d.W t z -
        ∑ i ∈ Finset.range (n+1), t^i * d.coeff.W i z) x‖ ≤ C*t^(n+1) := by
  obtain ⟨C,hC,hb⟩ := d.profile.remainder (n+1) m ha
  exact ⟨C,hC,Wall.small_iff.mpr hb⟩

lemma speed_deriv (m : ℕ) :
    Estimate fun C t => ∀ q ∈ kRange I₀,
      ‖iteratedFDeriv ℝ m (fun z => deriv (fun r => d.K r z) t) q‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := d.speed.derivative m one_pos
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa [K] using hb t ht

lemma fixed :
    Small fun t => (∀ y : ℝ, ∀ I ∈ Icc 0 I₀, d.K t (0,y,I) = d.coeff.K 0 (0,y,I)) ∧
      ∀ y s : ℝ, ∀ Z : Pt, action Z ≤ I₀ →
        d.W t (0,y,s,Z) = d.coeff.W 0 (0,y,s,Z) := by
  apply Wall.small_iff.mpr
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (d.speed.radii.fixed d.coeff.K),
    eventually_nhdsWithin_of_eventually_nhds (d.profile.radii.fixed d.coeff.W)] with t hk hw
  exact ⟨fun y I hj => hk _ (fun i => d.coeff.fixedK d.act d.geo d.range.2 i y hj),
    fun y s Z hz => hw _ (fun i => d.coeff.fixedW d.act d.geo d.range.2 i y s hz)⟩

theorem expansions : d.approx.Expansions g c I₀ := by
  refine ⟨d.coeff.K,d.coeff.W,fun x _ => congrFun d.coeff.start x,
    fun _ hr y s α _ hj => d.coeff.leading d.act d.geo d.range.2 hr y s α hj,
    fun i => ⟨d.speed.reg i,d.profile.reg i,fun a ha m => d.profile.bound i m a ha⟩,
    d.speed_error,fun n m _ ha => d.profile_error n m ha,d.fixed,d.speed_deriv,?_⟩
  exact fun i hi _ hr y _ hj => d.coeff.gauge d.act d.geo d.range.2 i hi hr y hj

end Built

end Tangential.PhaseBuild
