module
public import Proofs.SelectStress.Balance

/-! The two currents have compact normal support. This justifies differentiation and removes their normal flux. -/
@[expose] public noncomputable section
namespace Tangential.SelectStress
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f M V : Field} {i j : ℕ} {C B β R : ℝ}

open PhaseLine PhaseDecay

structure Slab (R : ℝ) (f : Field) : Prop where
  smooth : ContDiff ℝ ∞ f
  off : ∀ x : Pt, R < |x.2| → f =ᶠ[𝓝 x] (0:Field)

def sumLine (u : Field) : Line := fun t => ∫ s, u (t,s)

lemma Slab.add (hu : Slab R u) (hv : Slab R v) : Slab R (u+v) :=
  ⟨hu.smooth.add hv.smooth,fun x hx => by simpa using (hu.off x hx).add (hv.off x hx)⟩

lemma Slab.sub (hu : Slab R u) (hv : Slab R v) : Slab R (u-v) :=
  ⟨hu.smooth.sub hv.smooth,fun x hx => by simpa using (hu.off x hx).sub (hv.off x hx)⟩

lemma Slab.smul (hu : Slab R u) (a : ℝ) : Slab R (a • u) :=
  ⟨hu.smooth.const_smul a,fun x hx => by
    filter_upwards [hu.off x hx] with y hy
    simp [hy]⟩

lemma Slab.time (hu : Slab R u) : Slab R (dx u) :=
  ⟨dx_smooth hu.smooth,fun x hx => by simpa using TubeLap.dx_congr (hu.off x hx)⟩

lemma Slab.space (hu : Slab R u) : Slab R (dy u) :=
  ⟨dy_smooth hu.smooth,fun x hx => by simpa using TubeLap.dy_congr (hu.off x hx)⟩

lemma Slab.family (hu : Slab R u) : Family univ (CapField.slice u) :=
  sliced (R:=R) hu.smooth fun x hx => (hu.off x hx).eq_of_nhds

lemma Slab.int (hu : Slab R u) (t : ℝ) : Integrable (fun s => u (t,s)) :=
  PhaseLine.integrable hu.family.param (mem_univ (t,0,0))

lemma Slab.derivative (hu : Slab R u) (t : ℝ) :
    HasDerivAt (sumLine u) (sumLine (dx u) t) t := by
  have h := ((PhaseLine.total_reg hu.family.param (mem_univ (t,0,0))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t ((0:ℝ),(0:Pt))))
  simp only [show (0 : ℝ × Pt) = (0,0) from rfl,PhaseLine.total_step hu.family.param
    (mem_univ _),PhaseLine.total,CapField.time_step hu.smooth] at h
  exact h

lemma Slab.cancel (hu : Slab R u) (t : ℝ) : sumLine (dy u) t = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun s => slice_y (hu.smooth.differentiable (by simp)) (t,s)) (hu.space.int t) (hu.int t)

lemma Slab.sum_sub (hu : Slab R u) (hv : Slab R v) (t : ℝ) :
    sumLine (u-v) t = sumLine u t - sumLine v t :=
  integral_sub (hu.int t) (hv.int t)

lemma sum_smul (u : Field) (a t : ℝ) : sumLine (a • u) t = a * sumLine u t :=
  integral_const_mul a _

end Tangential.SelectStress
