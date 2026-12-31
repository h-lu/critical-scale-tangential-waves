module
public import Proofs.Blowup.Limit

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Laplacian

def turn (a : Circle) : Pt → Pt := Tangential.coord ∘ rotation a ∘ Tangential.coord.symm

lemma turn_smooth (a : Circle) : ContDiff ℝ ∞ (turn a) :=
  Tangential.coord.contDiff.comp ((rotation a).toContinuousLinearEquiv.contDiff.comp Tangential.coord.symm.contDiff)

lemma turn_complex (a : Circle) (f : Field) :
    onC (f ∘ turn a) = onC f ∘ rotation a := by
  funext z
  simp [onC,turn]

lemma lap_turn (a : Circle) {f : Field} (hf : ContDiff ℝ 2 f) :
    lap (f ∘ turn a) = lap f ∘ turn a := by
  have ht := hf.comp ((turn_smooth a).of_le (by simp))
  have he : onC (lap (f ∘ turn a)) = onC (lap f ∘ turn a) := by
    rw [← lap_onC ht,turn_complex,TauCeti.laplacian_comp_linearIsometryEquiv_right,
      lap_onC hf,turn_complex]
  funext p
  obtain ⟨z,rfl⟩ := Tangential.coord.surjective p
  exact congrFun he z

lemma unit_complex {v : Pt} (h : mag v = 1) : ‖Tangential.coord.symm v‖ = 1 := by
  have hd : ‖Tangential.coord.symm v‖ ^ 2 = (1:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,← h,← Arc.mag_dot]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hd

def direction {g : Geometry} (hg : g.Admissible) (y : ℝ) : Circle :=
  ⟨Tangential.coord.symm (g.normal y),by
    change Tangential.coord.symm (g.normal y) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact unit_complex (hg.frame.n_unit y)⟩

lemma projection {g : Geometry} (hg : g.Admissible) (y : ℝ) (z : Pt) :
    dot2 (g.normal y) (turn (direction hg y) z) = z.1 := by
  have he : (g.normal y).1^2 + (g.normal y).2^2 = 1 := by
    rw [← mag_sq,hg.frame.n_unit,one_pow]
  let v := g.normal y
  change v.1*((Tangential.coord.symm v)*(Tangential.coord.symm z)).re +
    v.2*((Tangential.coord.symm v)*(Tangential.coord.symm z)).im = _
  rw [Complex.mul_re,Complex.mul_im]
  change v.1*(v.1*z.1-v.2*z.2)+v.2*(v.1*z.2+v.2*z.1) = z.1
  unfold v
  linarith only [congrArg (· * z.1) he]

lemma affine_turn {g : Geometry} (hg : g.Admissible) (y t : ℝ) (z : Pt) :
    affine g y t (turn (direction hg y) z) = t + g.κ y*z.1 := by
  have he : g.κ y • g.normal y = grad g.q (g.γ y) := smul_inv_smul₀ (hg.pos y).ne' _
  rw [affine,← he,Arc.dot_left,projection]

end Tangential.Wall.Blowup
