module
public import Proofs.PhaseBracket.Average

/-! The action derivative formula for the section area, including the central section. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBracket
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLine
open PhaseDecay hiding wave

variable {U : Set Point} {u v w a : Data} {p : Point} {s t r : ℝ}
  {k : Point → ℝ} {V : Point → Point}

open PhaseAverage PhaseUpper PhaseAction

def ray (p : Point) (r : ℝ) : Point := (p.1,p.2.1,r • p.2.2)

lemma ray_one (p : Point) : ray p 1 = p := by simp [ray]
lemma ray_d (p : Point) : HasDerivAt (ray p) (PhaseOrbit.radial p) 1 :=
  (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
    (by simpa using (hasDerivAt_id' (1:ℝ)).smul_const p.2.2))

lemma level_d (p : Point) :
    HasDerivAt (PhaseScalar.level ∘ ray p) (2 * PhaseScalar.level p) 1 := by
  have he : PhaseScalar.level ∘ ray p = fun r => r^2 * PhaseScalar.level p := by
    funext r
    simp only [Function.comp_apply,PhaseScalar.level,ray,action,dot2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  simpa using ((hasDerivAt_id' (1:ℝ)).pow 2).mul_const (PhaseScalar.level p)

lemma action_d {K : Speed} (hk : ContDiffAt ℝ ∞ K (toSpeed p)) :
    HasDerivAt ((K ∘ toSpeed) ∘ ray p)
      ((2 * PhaseScalar.level p) * dir j K (toSpeed p)) 1 := by
  have he : HasDerivAt (toSpeed ∘ ray p) ((2 * PhaseScalar.level p) • j) 1 := by
    simp only [j,Prod.smul_mk,smul_eq_mul,mul_zero,mul_one]
    exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (level_d p))
  have hd : DifferentiableAt ℝ K ((toSpeed ∘ ray p) 1) := by
    rw [Function.comp_apply,ray_one]
    exact hk.differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt _ he
  rw [map_smul,smul_eq_mul,Function.comp_apply,ray_one] at hh
  exact hh

variable {K : Speed} (hs : Stable U) (hu : Family U u) (hv : Family U v)
  (hk : Smooth U K) (he : ∀ q ∈ U, K (toSpeed q) = PhaseLaw.flux u v q - PhaseScalar.level q)

include hs hu hv hk he

lemma away (hp : p ∈ U) (hl : 0 < PhaseScalar.level p) :
    rotationAverage (area u v) p + 1 = -dir j K (toSpeed p) := by
  have hf : DifferentiableAt ℝ (PhaseLaw.flux u v) (ray p 1) := by
    rw [ray_one]
    exact (mean_smooth hs hv (angular_family hu) hp).differentiableAt (by simp)
  have hd := hf.hasFDerivAt.comp_hasDerivAt _ (ray_d p)
  rw [ray_one] at hd
  have hh := (action_d (hk _ hp)).unique
    ((hd.sub (level_d p)).congr_of_eventuallyEq (f₁:=(K ∘ toSpeed) ∘ ray p) (by
      filter_upwards [(ray_d p).continuousAt.eventually
        (hu.opened.mem_nhds (show ray p 1 ∈ U by rwa [ray_one]))] with r hr
      exact he _ hr))
  apply mul_left_cancel₀ (show 2 * PhaseScalar.level p ≠ 0 by positivity)
  rw [mul_add,average hs hu hv hp]
  linarith

lemma descent (hp : p ∈ U) : rotationAverage (area u v) p + 1 = -dir j K (toSpeed p) := by
  have hc := smooth_avg (sweep_motion hu.opened hs) (continuous_const (y:=tau⁻¹))
    (area_regular hu hv)
  exact PhaseScalar.through (a:=fun q => rotationAverage (area u v) q + 1)
    (b:=fun q => -dir j K (toSpeed q)) (hu.opened.mem_nhds hp)
    ((hc.contDiffAt (hu.opened.mem_nhds hp)).continuousAt.add continuousAt_const)
    (((hk.next j).compose.contDiffAt (hu.opened.mem_nhds hp)).continuousAt.neg)
    fun _ hq hl => away hs hu hv hk he hq hl

end Tangential.PhaseBracket
