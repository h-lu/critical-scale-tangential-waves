module
public import Proofs.CapEmbed.Cell

/-! Identification of both frozen columns of the state with the physical cell data. -/
@[expose] public noncomputable section
namespace Tangential.CapEmbed
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ}  {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e : ℝ} {u v : Field} {F : ℝ → Field} {P₀ : Line}
    {X Y : Pt}

lemma pack_equal {U : Data} {L : Set Point} (hu : PhaseDecay.Family L U)
    (hp : p ∈ L) (hq : q ∈ L) (he : pack (U p) = pack (U q)) : U p = U q := by
  refine Measure.eq_of_ae_eq (μ:=volume) ?_ (hu.param.base.normal_cont hp) (hu.param.base.normal_cont hq)
  have ha := rep (PhaseLine.square hu.param hp)
  rw [he] at ha
  exact ha.symm.trans (rep (PhaseLine.square hu.param hq))

lemma disk (hi : I ∈ Icc 0 I₀) (y α : ℝ) : ((1,y,polar I α) : Point) ∈ zone I₀ :=
  ⟨⟨zero_le_one,le_rfl⟩,(PhaseDisk.act_eq hi.1 α).trans_le hi.2⟩

variable (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀)
include d hi

lemma local_mem (y : ℝ) : g.jy y I ∈ Ico 0 c.jMax :=
  d.geo.local_action d.act ⟨hi.1,hi.2.trans_lt d.range.2⟩ y

lemma leading (y s α : ℝ) :
    d.coeff.u 0 (1,y,polar I α) s =
      twoThirds (g.κ y) * c.F (g.jy y I) (third (g.κ y)*s,α) := by
  have he := d.coeff.leading d.act d.geo d.range.2 (ρ:=1) ⟨zero_le_one,le_rfl⟩ y s α hi
  rw [Geometry.Wpath,d.geo.path_one] at he
  exact he

lemma orbit (y s α t : ℝ) :
    d.coeff.u 0 (sweep (1,y,polar I α) (g.K₀ c y I * t)) s =
      twoThirds (g.κ y) * cell c (g.jy y I) α (third (g.κ y)*s,third (g.κ y)*t) := by
  have hk := speed d.act (local_mem d hi y)
  rw [sweep,PhaseGraph.spin_polar,leading d hi,cell,shift,stretch_apply,Geometry.K₀]
  rw [mul_add,mul_div_cancel₀ _ hk.ne',mul_assoc,mul_left_comm]

lemma trace (y s α : ℝ) :
    d.coeff.u 0 (1,y,polar I α) s =
      twoThirds (g.κ y) * cell c (g.jy y I) α (third (g.κ y)*s,0) := by
  simpa only [mul_zero,sweep_zero] using orbit d hi y s α 0

lemma velocity (y s α : ℝ) :
    d.coeff.v 0 (1,y,polar I α) s =
      twoThirds (g.κ y) *
        (dy (cell c (g.jy y I) α) (third (g.κ y)*s,0) * third (g.κ y)) := by
  let p : Point := (1,y,polar I α)
  have hp := (zone_patch d (disk hi y α)).1
  have hs : HasDerivAt (fun t => sweep p (g.K₀ c y I * t))
      (g.K₀ c y I • vector p) 0 := by
    simpa only [mul_zero,mul_one,sweep_zero,Function.comp_def] using!
      (sweep_deriv p (g.K₀ c y I * 0)).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_mul (g.K₀ c y I))
  have hr : HasDerivAt (fun t => d.coeff.u 0 (sweep p (g.K₀ c y I * t)) s)
      (g.K₀ c y I * theta (d.coeff.u 0) p s) 0 := by
    have ht : DifferentiableAt ℝ (fun q => d.coeff.u 0 q s) (sweep p (g.K₀ c y I * 0)) := by
      rw [mul_zero,sweep_zero]
      exact (d.coeff.regular d.act d.geo 0).family.param.base.diff hp s
    simpa only [mul_zero,sweep_zero,map_smul,smul_eq_mul] using! ht.hasFDerivAt.comp_hasDerivAt (f:=fun t => sweep p (g.K₀ c y I * t)) 0 hs
  have hw := (cell_good d.act (local_mem d hi y) α).1.1.differentiable (by decide)
  have ht := ((slice_y hw (third (g.κ y)*s,third (g.κ y)*0)).comp 0
    ((hasDerivAt_id' (0:ℝ)).const_mul (third (g.κ y)))).const_mul (twoThirds (g.κ y))
  simp only [mul_zero,mul_one] at ht
  have he : d.coeff.v 0 p s = g.K₀ c y I * theta (d.coeff.u 0) p s := by
    rw [d.coeff.expansion.momentum,d.coeff.expansion.profile,PhaseStep.first,
      Pi.mul_apply,Pi.mul_apply,PhaseDecay.scalar,PhaseScale.rate_eq hp]
    simp only [p,PhaseScale.principal,Geometry.Kpath,d.geo.path_one,PhaseDisk.act_eq hi.1]
    rfl
  exact he.trans (hr.unique (ht.congr_of_eventuallyEq (Eventually.of_forall (orbit d hi y s α))))

end Tangential.CapEmbed
