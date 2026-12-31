module
public import Proofs.PhaseSection.Average

/-! The true metric, normal momentum, and differentiation with phase-independent multipliers. -/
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

lemma line (hu : Family U u) (hp : p ∈ U) (q : Point) (s : ℝ) :
    HasDerivAt (fun r : ℝ => u (p + r • q) s) (step q u p s) 0 := by
  have hd : HasDerivAt (fun r : ℝ => p + r • q) q 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add p
  have hh : DifferentiableAt ℝ (fun y => u y s) (p + (0:ℝ) • q) := by
    rw [zero_smul,add_zero]
    exact hu.param.base.diff hp s
  have he := hh.hasFDerivAt.comp_hasDerivAt _ hd
  rw [zero_smul,add_zero] at he
  exact he

def fixed (w : Data) := ∀ p q : Point, q.1 = 0 → q.2.1 = 0 → ∀ r : ℝ, w (p+r • q) = w p

lemma parallel (hu : Family U u) (hv : Family U v) (ha : fixed w)
    (he : EqOn u (w*v) U) : Parallel U w u v := by
  intro p hp q hq hr s
  apply (line hu hp q s).unique
  refine ((line hv hp q s).const_mul (w p s)).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun r : ℝ => p+r • q) 0 := by fun_prop
  filter_upwards [hc.eventually (hu.opened.mem_nhds (show p + (0:ℝ) • q ∈ U by simpa))]
    with r h
  rw [he h,Pi.mul_apply,Pi.mul_apply,ha p q hq hr r]

variable (d : Built g c A I)

def metric (t : ℝ) := PhaseInterior.read (d.approx.metric g t)
def state (t : ℝ) := PhaseInterior.read (d.approx.extendedB g c A t)
def normal (t : ℝ) := metric d t * dn (pos d t)

lemma fixed_metric (t : ℝ) : fixed (metric d t) := by
  intro p q hq hr r
  funext s
  simp [metric,PhaseInterior.read,Approximation.metric,hq,hr]

lemma fixed_state (t : ℝ) : fixed (state d t) := by
  intro p q hq hr r
  funext s
  simp [state,PhaseInterior.read,Approximation.extendedB,hq,hr]

lemma local_metric (ht : d.Valid t) :
    Local (interior g c) (2/√t) (metric d t - 1) := by
  constructor
  · exact fun _ _ _ => ((metric_smooth d t).comp PhasePath.split.symm.contDiff).contDiffAt.sub
      contDiffAt_const
  intro p hp s hs
  have hh := (div_lt_iff₀ (sqrt_pos.mpr ht.1)).mp hs
  have hx : d.approx.ξ₀ (√t*s) = 0 := PhaseSeries.vanishes d.outer (by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm]; exact hh.le)
  simp [metric,PhaseInterior.read,Approximation.metric,hx]

lemma normal_family (ht : d.Valid t) : Family (interior g c) (normal d t) := by
  have ha := (local_metric d ht).family (opened d.geo c)
  have hu : Family (interior g c) (dn (pos d t)) := (profile d ht).d
  have h := (ha.mul hu).add hu
  rwa [sub_mul,one_mul,sub_add_cancel] at h

lemma normal_parallel (ht : d.Valid t) :
    Parallel (interior g c) (metric d t) (normal d t) (dn (pos d t)) :=
  parallel (normal_family d ht) (profile d ht).d (fixed_metric d t) (fun _ _ => rfl)

end Tangential.PhaseSection
