module
public import Proofs.CylColumns.Equations

/-! Evaluation and periodicity of the angular and radial derivatives on the long cover. -/
@[expose] public noncomputable section
namespace Tangential.CylColumns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open PhaseDecay hiding wave
open PhasePath PhaseOrbit PhaseGraph PhaseFlux PhaseInterior PhaseUpper PhaseSection

variable {p q : Point} {u : Data} {v : Pt} {α : ℝ}


def dir (v : Pt) (α : ℝ) := PhaseSection.insert (arm v α)
def column (d : Built g c A I₀) (h ρ I δ : ℝ) (F : Profile) (v : Pt) : Field :=
  fun x => fderiv ℝ F (d.approx.longPoint h ρ I δ x) (dir v (phase d h ρ I δ x.2))

lemma eq_column (z : CylPath.Path d h ρ I) {F : Profile}
    (hf : Family (PhaseInterior.patch g c) (PhaseInterior.read F)) (δ : ℝ) (v : Pt) :
    carried d h ρ I δ (PhaseInterior.read F) v = column d h ρ I δ F v := by
  funext x
  exact step_write hf (in_patch z δ x.2) (arm v (phase d h ρ I δ x.2)) x.1

lemma col_E (z : CylPath.Path d h ρ I) (δ : ℝ) (v : Pt) :
    E d h ρ I δ v = column d h ρ I δ (d.W h) v :=
  eq_column z (profile d z.valid) δ v

lemma col_J (z : CylPath.Path d h ρ I) (δ : ℝ) (v : Pt) :
    J d h ρ I δ v = column d h ρ I δ (d.approx.momentum g h) v :=
  eq_column z (momentum d z.valid) δ v

lemma yper {F : Profile} (hp : Function.Periodic F (yShift g)) (ρ y s : ℝ) (Z : Pt) :
    fderiv ℝ F (ρ,y+g.ell,s,Z) = fderiv ℝ F (ρ,y,s,Z) := by
  have he : fderiv ℝ F ((ρ,y,s,Z) + yShift g) = fderiv ℝ F (ρ,y,s,Z) := by
    rw [← fderiv_comp_add_right,show (fun x => F (x+yShift g)) = F from funext hp]
  simpa only [yShift,Prod.mk_add_mk,add_zero] using he

lemma per_W (d : Built g c A I₀) (h : ℝ) : Function.Periodic (d.W h) (yShift g) := by
  rintro ⟨ρ,y,s,Z⟩
  simp only [yShift,Prod.mk_add_mk,add_zero,d.periodW]

lemma per_V (d : Built g c A I₀) (h : ℝ) :
    Function.Periodic (d.approx.momentum g h) (yShift g) := by
  rintro ⟨ρ,y,s,Z⟩
  simp only [yShift,Prod.mk_add_mk,add_zero,Approximation.momentum,drift,
    show d.approx.W = d.W from rfl,show d.approx.K = d.K from rfl,yper (per_W d h),
    d.periodK,Approximation.metric,d.geo.frame.curvature_period y]

lemma col_per (z : Circuit d h ρ I n) {F : Profile} (hf : Function.Periodic F (yShift g))
    (δ : ℝ) (v : Pt) : Period (column d h ρ I δ F v) (g.ell/h) := by
  funext x
  simp only [shift,column,z.periodic,dir,z.increment,(arm_per v).nat_mul n _,yper hf]
  rfl

lemma E_per (z : Circuit d h ρ I n) (δ : ℝ) (v : Pt) :
    Period (E d h ρ I δ v) (g.ell/h) := by
  rw [col_E z.toPath]
  exact col_per z (per_W d h) δ v

lemma J_per (z : Circuit d h ρ I n) (δ : ℝ) (v : Pt) :
    Period (J d h ρ I δ v) (g.ell/h) := by
  rw [col_J z.toPath]
  exact col_per z (per_V d h) δ v

lemma dir_smooth (v : Pt) : ContDiff ℝ ∞ (dir v) := by
  unfold dir PhaseSection.insert arm phaseDir spin
  dsimp only
  fun_prop

lemma col_smooth (z : CylPath.Path d h ρ I) {F : Profile}
    (hf : ∀ x ∈ wRange I₀, ContDiffAt ℝ ∞ F x) (v : Pt) :
    ContDiff ℝ ∞ (fun p : ℝ × Pt => column d h ρ I p.1 F v p.2) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Pt => phase d h ρ I 0 p.2.2) :=
    (z.smooth 0).comp (f:=fun p : ℝ × Pt => p.2.2) (by fun_prop)
  simp only [phase,add_zero] at hs
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  exact (((hf _ (z.point p.1 p.2)).fderiv_right (m:=∞) (by simp)).comp p
    z.long_smooth.contDiffAt).clm_apply ((dir_smooth v).comp
      (hs.add (contDiff_fst (F:=Pt)))).contDiffAt

lemma E_smooth (z : CylPath.Path d h ρ I) (v : Pt) :
    ContDiff ℝ ∞ (fun p : ℝ × Pt => E d h ρ I p.1 v p.2) := by
  simp_rw [col_E z]
  exact col_smooth z (fun _ hx => d.profile.smooth 0 z.pos hx) v

lemma J_smooth (z : CylPath.Path d h ρ I) (v : Pt) :
    ContDiff ℝ ∞ (fun p : ℝ × Pt => J d h ρ I p.1 v p.2) := by
  simp_rw [col_J z]
  apply col_smooth z
  intro x hx
  have hp := zone_patch d (PhaseWindow.param_mem hx)
  exact (PhaseJoint.smoothAt (momentum d z.valid) hp x.2.2.1).comp x
    PhasePath.split.contDiff.contDiffAt

end Tangential.CylColumns
