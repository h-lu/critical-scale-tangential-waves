module
public import Proofs.PhaseWindow.Bridge

/-! Normal position and the moving cutoffs, on the whole line or on a restricted tube. -/
@[expose] public noncomputable section
namespace Tangential.PhaseMetric
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

variable {D : Domain WPoint} {ζ : Line} {r R : ℝ}

def sCoord : WPoint →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Point ℝ).comp split.toContinuousLinearEquiv.toContinuousLinearMap

def mask (ζ : Line) : ℝ → Profile := fun t x => ζ (√t * x.2.2.1)

lemma position (hd : D.normal = normal) : Moderate D 0 (fun _ => normal) := by
  intro m
  induction m with
  | zero =>
    refine ⟨Eventually.of_forall fun _ _ _ => sCoord.contDiff.contDiffAt,
      1,zero_le_one,1,one_pos,Eventually.of_forall fun t x _ => ?_⟩
    simp only [weight,hd,pow_zero,one_mul,mul_one]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  | succ m ih =>
    refine ⟨ih,fun v => ((const D (sCoord v)).moderate m).congr ?_⟩
    refine Eventually.of_forall fun t x _ => Eventually.of_forall fun y => ?_
    change sCoord v = fderiv ℝ sCoord y v
    rw [sCoord.fderiv]

lemma mask_bound (hz : Cutoff ζ r R) (D : Domain WPoint) : Bounded D 0 (mask ζ) := by
  let L := fun t : ℝ => √t • sCoord
  have he (t) : mask ζ t = ζ ∘ L t := rfl
  refine bounded_of (Eventually.of_forall fun t x _ =>
    (hz.1.comp (L t).contDiff).contDiffAt) ?_
  intro m
  obtain ⟨C,hC,hb⟩ := PhaseSeries.supported_bound hz.1 (PhaseSeries.compact_support hz) m
  refine ⟨C*(‖sCoord‖^m+1),by positivity,?_⟩
  filter_upwards [Wall.Jet.small_one] with t ht x _
  have hl : ‖L t‖ ≤ ‖sCoord‖ := by
    rw [show L t = √t • sCoord from rfl,norm_smul,Real.norm_of_nonneg (sqrt_nonneg t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sqrt_le_one.mpr ht.2)
  rw [he,pow_zero,mul_one]
  exact (restrict_le (L t) hz.1.contDiffAt m).trans (mul_le_mul (hb _)
    ((pow_le_pow_left₀ (norm_nonneg _) hl _).trans (lt_add_one _).le) (by positivity) hC.le)

lemma mask_inside (hz : Cutoff ζ r R) (hx : |√t * x.2.2.1| < r) :
    mask ζ t =ᶠ[𝓝 x] 1 := by
  have hc : Continuous (fun z : WPoint => |√t*z.2.2.1|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (ge_mem_nhds hx)] with y hy
  exact hz.2.1 _ hy

lemma mask_outside (hz : Cutoff ζ r R) (hx : R < |√t * x.2.2.1|) :
    mask ζ t =ᶠ[𝓝 x] 0 := by
  have hc : Continuous (fun z : WPoint => |√t*z.2.2.1|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (le_mem_nhds hx)] with y hy
  exact PhaseSeries.vanishes hz hy

lemma mask_error (hz : Cutoff ζ r R) (hr : 0 < r) (I : ℝ) (n : ℕ) :
    Moderate (PhaseWindow.window I) n (mask ζ - 1) := by
  have ho : Moderate (PhaseWindow.window I) 0 1 := (const _ 1).moderate
  apply Moderate.away ((mask_bound hz _).moderate.sub ho) hr
  refine Eventually.of_forall fun t x _ hx => ?_
  filter_upwards [mask_inside hz (x:=x) hx] with y hy
  rw [Pi.sub_apply,Pi.sub_apply,hy]
  simp

end Tangential.PhaseMetric
