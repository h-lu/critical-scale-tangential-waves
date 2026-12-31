module
public import Proofs.PhaseSection.Transport

/-! A uniform inverse for the physical angular speed on the closed disk. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseBuild PhaseInterior PhaseBracket PhaseLine PhaseBound
open PhaseDecay hiding wave
open PhaseFlux PhaseUpper PhaseAverage

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y ρ : ℝ} {x : WPoint} {q p : Point} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v w : Data} {F G : ℝ → Data} {f : Profile}

def inject : Point →L[ℝ] WPoint :=
  LinearMap.toContinuousLinearMap {
    toFun := insert
    map_add' := by intro p q; simp [insert]
    map_smul' := by intro a p; simp [insert] }

lemma restrict {H : ℝ → Profile} (h : Bounded (PhaseWindow.window I) n H) :
    Bounded (bandD I) n (fun t => H t ∘ inject) := by
  intro m
  induction m generalizing H with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h.base
    refine ⟨?_,C,hC,?_⟩
    · filter_upwards [h.reg] with t ht p hp
      exact (ht (inject p) hp).comp p inject.contDiff.contDiffAt
    filter_upwards [hb] with t ht p hp
    simpa only [Function.comp_apply,weight,zero_mul] using ht (inject p) hp
  | succ m ih =>
    refine ⟨ih h,fun v => (ih (h.next (inject v))).congr ?_⟩
    filter_upwards [h.reg.differentiable] with t ht p hp
    filter_upwards [inject.continuous.continuousAt.eventually (ht (inject p) hp)] with y hy
    simp only [PhaseBound.diff,Function.comp_apply,fderiv_comp y hy (inject.differentiable _),
      inject.fderiv,ContinuousLinearMap.comp_apply]

lemma inverse {H : ℝ → Point → ℝ} (h : Bounded (bandD I) 0 H) {a : ℝ} (ha : 0 < a)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ zone I, a ≤ H t x) :
    Bounded (bandD I) 0 (H⁻¹) := by
  let c : ℝ → Point → ℝ := fun _ _ => a⁻¹
  have hc : Moderate (bandD I) 0 c := (const _ _).moderate
  have he : Moderate (bandD I) 0 (c*H) := hc.mul h.moderate
  have hl' : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ (bandD I).set t, 1/2 ≤ (c*H) t x := by
    filter_upwards [hl] with t ht x hx
    change (1:ℝ)/2 ≤ a⁻¹ * H t x
    rw [← div_eq_inv_mul,le_div_iff₀ ha]
    linarith [ht _ hx]
  have hi : Moderate (bandD I) 0 (H⁻¹) := by
    have hh : c * (c*H)⁻¹ = H⁻¹ := by
      funext t x
      change a⁻¹ * (a⁻¹ * H t x)⁻¹ = (H t x)⁻¹
      rw [mul_inv,inv_inv,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
    rw [← hh]
    exact hc.mul (he.inv hl')
  apply hi.map
  rintro f ⟨b,_,C,hC,hb⟩
  exact ⟨C,hC,by simpa [weight,bandD,PhaseWindow.disk] using hb⟩

variable (d : Built g c A I)

lemma positive : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ zone I, 0 < freq d t p := by
  obtain ⟨a,C,ha,_,hh⟩ := d.margins
  exact hh.mono (fun _ ht _ hp => ha.trans_le (ht _ (in_range hp)).1.1)

lemma reciprocal : Bounded (bandD I) 0 (freq d)⁻¹ := by
  obtain ⟨a,C,ha,_,hh⟩ := d.margins
  exact inverse (restrict (PhaseWindow.pull_bounded d.geo (PhaseWindow.actualK d))) ha
    (hh.mono fun _ ht _ hp => (ht _ (in_range hp)).1.1)

end Tangential.PhaseSection
