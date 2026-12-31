module
public import Proofs.Jet.Principal

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Blowup
variable {g : Geometry} {c : Cells}

lemma straight (hg : g.Admissible) (c : Cells) (y : ℝ) :
    principal g c y ∘ turn (direction hg y) =
    twoThirds (g.κ y) • lens 0 (third (g.κ y)) (liftLine c.upper) := by
  funext z
  simp [principal,Geometry.B₀,projection,lens,Blowup.move,liftLine]

lemma principal_pde (hg : g.Admissible) (hc : c.Lines) (y : ℝ) (z : Pt) :
    lap (principal g c y) z = principal g c y z * principal g c y z + forcing0 g y z := by
  have hsur : Function.Surjective (turn (direction hg y)) :=
    Tangential.coord.surjective.comp ((rotation _).surjective.comp Tangential.coord.symm.surjective)
  obtain ⟨w,rfl⟩ := hsur z
  have hs : ContDiff ℝ 2 (liftLine c.upper) := hc.1.1.comp contDiff_fst
  have he := congrFun (lap_turn (direction hg y) (c2 (principal_smooth hc g y))) w
  rw [straight,lap_smul,lens_lap hs,lap_line] at he
  have ht : g.κ y • g.normal y = grad g.q (g.γ y) := smul_inv_smul₀ (hg.pos y).ne' _
  rw [← Function.comp_apply (f:=lap (principal g c y)) (g:=turn (direction hg y)),← he]
  simp only [Pi.smul_apply,smul_eq_mul,principal,Geometry.B₀,lens,Function.comp_apply,
    Blowup.move,zero_add,liftLine,Prod.smul_fst,projection,forcing0,Pi.neg_apply,
    Pi.mul_apply,linearQ,← ht,Arc.dot_left]
  have hk := hg.pos y
  rw [third_sq hk]
  have hl := hc.1.2.1 (third (g.κ y)*w.1)
  have hq := Blowup.factor hk
  linear_combination -(twoThirds (g.κ y))^2 * hl -
    (third (g.κ y)*twoThirds (g.κ y)+g.κ y)*w.1^2 * hq

end Tangential.Wall.Jet
