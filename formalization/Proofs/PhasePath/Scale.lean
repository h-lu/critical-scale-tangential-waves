module
public import Proofs.PhasePath.Uniform

/-! The slope deformation as smooth coefficients on the open set of positive slopes. -/
@[expose] public noncomputable section
namespace Tangential.PhasePath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay PhaseDisk PhaseGraph Galerkin

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {I I₀ ρ y s α a : ℝ}
  {Z : Pt} {p : Point} {x : WPoint} {q : KPoint} {u v : Point → Line} {K : Speed}

def slope (g : Geometry) (z : Pt) := g.slopePath z.1 z.2
def scale (g : Geometry) (z : Pt) := third (slope g z)
def amp (g : Geometry) (z : Pt) := twoThirds (slope g z)
def power (g : Geometry) (z : Pt) := fourThirds (slope g z)
def localZ (g : Geometry) (p : Point) := (amp g (p.1,p.2.1))⁻¹ • p.2.2

variable {z : Pt} (hg : g.Admissible)
include hg

lemma slope_smooth : ContDiff ℝ ∞ (slope g) := by
  have hc : ContDiff ℝ ∞ (fun t => third (g.κ t)) := hg.smooth_pow _
  have hc' := hc.comp (contDiff_snd (E:=ℝ))
  unfold slope Geometry.slopePath
  exact (((contDiff_const.sub contDiff_fst).mul contDiff_const |>.div_const _).add
    (contDiff_fst.mul hc')).pow _

lemma scale_smooth (hz : 0 < slope g z) : ContDiffAt ℝ ∞ (scale g) z :=
  (slope_smooth hg).contDiffAt.rpow_const_of_ne hz.ne'
lemma amp_smooth (hz : 0 < slope g z) : ContDiffAt ℝ ∞ (amp g) z :=
  (slope_smooth hg).contDiffAt.rpow_const_of_ne hz.ne'
lemma power_smooth (hz : 0 < slope g z) : ContDiffAt ℝ ∞ (power g) z :=
  (slope_smooth hg).contDiffAt.rpow_const_of_ne hz.ne'

lemma slope_period (ρ y : ℝ) : g.slopePath ρ (y+g.ell) = g.slopePath ρ y := by
  unfold Geometry.slopePath
  rw [hg.k_period y]

lemma localZ_smooth (hp : p ∈ band g c) : ContDiffAt ℝ ∞ (localZ g) p :=
  (((amp_smooth hg (z:=(p.1,p.2.1)) hp.1).comp p
    (f:=fun x : Point => (x.1,x.2.1)) (by fun_prop)).inv
      (twoThirds_pos hp.1).ne').smul (by fun_prop)

lemma open_band (c : Cells) : IsOpen (band g c) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  let A := fun x : Point => (x.1,x.2.1)
  have ha : ContinuousAt A p := by unfold A; fun_prop
  have hb : ContinuousAt (fun x : Point => action x.2.2) p :=
    (act_analytic _).continuousAt.comp (continuousAt_snd.comp continuousAt_snd)
  have hs := ((slope_smooth hg).continuous.continuousAt.comp ha).eventually (lt_mem_nhds hp.1)
  have he : ContinuousAt (fun x : Point => action x.2.2 / power g (A x)) p :=
    hb.div ((power_smooth hg (z:=A p) hp.1).continuousAt.comp ha) (fourThirds_pos hp.1).ne'
  exact hs.and (he.eventually (gt_mem_nhds hp.2))

omit hg in
lemma localZ_action (hp : 0 < slope g (p.1,p.2.1)) :
    action (localZ g p) = action p.2.2 / power g (p.1,p.2.1) := by
  simp only [localZ,action,dot2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    amp,power,← twoThirds_sq hp,inv_eq_one_div]
  ring

lemma change (c : Cells) :
    PhaseJoint.Change (band g c) (domain c) (localZ g) (fun p => scale g (p.1,p.2.1)) := by
  refine ⟨open_band hg c,?_,fun _ hp => localZ_smooth hg hp,fun p hp =>
    (scale_smooth hg (z:=(p.1,p.2.1)) hp.1).comp p
      (f:=fun x : Point => (x.1,x.2.1)) (by fun_prop),fun p hp => third_pos hp.1⟩
  intro p hp
  change action _ < _
  rw [localZ_action hp.1]
  exact hp.2

end Tangential.PhasePath
