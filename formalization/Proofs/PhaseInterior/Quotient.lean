module
public import Proofs.PhaseInterior.Patch

/-! The exact momentum and both section fields are smooth families on the open neighbourhood. -/
@[expose] public noncomputable section
namespace Tangential.PhaseInterior
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseBuild PhaseOrbit
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a R : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v : Data} {p : Point} {f : Profile}

variable (d : Built g c A I)

variable (ht : d.Valid t)

lemma metric_smooth (t : ℝ) : ContDiff ℝ ∞ (d.approx.metric g t) := by
  have hh : ContDiff ℝ ∞ d.approx.ξ₀ := d.outer.1
  have ha := (SectionCut.curvature_reg d.geo).smooth
  have hh' : ContDiff ℝ ∞ (fun x : WPoint => d.approx.ξ₀ (√t*x.2.2.1)) :=
    hh.comp (f:=fun x : WPoint => √t*x.2.2.1) (by fun_prop)
  clear hh
  exact contDiff_const.add ((show ContDiff ℝ ∞ (fun x : WPoint =>
    x.1*g.curvature x.2.1*t*x.2.2.1) by fun_prop).mul hh')

include ht

lemma local_metric :
    Local (patch g c) (2/√t) (read (fun x => (d.approx.metric g t x)⁻¹ - 1)) := by
  constructor
  · intro p hp s
    have ha : 1/2 ≤ d.approx.metric g t (split.symm (p,s)) := ht.2.2.2 _ (le_of_lt hp.2)
    have hn : d.approx.metric g t (split.symm (p,s)) ≠ 0 := by linarith
    exact (((metric_smooth d t).comp split.symm.contDiff).contDiffAt.inv hn).sub contDiffAt_const
  intro p hp s hs
  have hh := (div_lt_iff₀ (sqrt_pos.mpr ht.1)).mp hs
  have hx : d.approx.ξ₀ (√t*s) = 0 := PhaseSeries.vanishes d.outer (by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm]; exact hh.le)
  simp [read,Approximation.metric,hx]

theorem momentum : Family (patch g c) (read (d.approx.momentum g t)) := by
  have hh := (local_metric d ht).family (opened d.geo c)
  have hu := numerator d ht.1
  refine (hu.add (hu.mul hh)).congr (fun p hp => ?_)
  funext s
  simp only [Pi.add_apply,Pi.mul_apply,read,Approximation.momentum,Built.approx,
    div_eq_mul_inv]
  ring

lemma profile : Family (patch g c) (read (d.approx.W t)) :=
  narrow (realizedW d ht.1)

lemma angular : Family (patch g c) (read (Tangential.angular (d.approx.W t))) := by
  have hu := realizedW d ht.1
  refine (narrow hu.angular).congr (fun p hp => ?_)
  funext s
  exact (PhaseWindow.write_angular hu (x:=(p.1,p.2.1,s,p.2.2)) hp.1).symm

end Tangential.PhaseInterior
