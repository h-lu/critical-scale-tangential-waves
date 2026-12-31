module
public import Proofs.MovingTest.Pair

/-! The section Green identity, with derivatives on the two scalar test moments. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g R V : Field} {p q r : Line} {u : Jet}

lemma proj_symm (f g : Field) : proj f g = proj g f := by
  ext z
  simp only [proj,mul_comm]

lemma proj_op (hR : Good R) (hf : Good f) (hV : Moderate V) (z : ℝ) :
    proj R (op V f) z = proj R (V*f) z - (proj R (dx (dx f)) z + proj R (dy (dy f)) z) := by
  unfold proj op lap
  simp only [Pi.sub_apply,Pi.add_apply,sub_mul,add_mul]
  have ha := ((hf.x.x.mul hR).int z)
  have hb := ((hf.y.y.mul hR).int z)
  erw [integral_sub (((hf.mul_left hV).mul hR).int z) (ha.add hb),integral_add ha hb]
  rfl

lemma proj_op_move (hR : Good R) (hf : Good f) (hV : Moderate V) (z : ℝ) :
    proj R (op V f) z = proj (op V R) f z + 2 * deriv (proj (dy R) f) z -
      deriv (deriv (proj R f)) z := by
  have he : proj R (V*f) = proj f (V*R) := by
    ext t
    simp only [proj,Pi.mul_apply,mul_right_comm _ (f _) (R _)]
  rw [proj_op hR hf hV,proj_symm (op V R) f,proj_op hf hR hV,he,
    hR.green hf.x,hR.x.green hf,proj_symm (dx (dx R)) f,proj_symm f (dy (dy R)),
    hR.projected_deriv hf,deriv_add ((hR.projected hf.y).differentiable (by simp) z)
      ((hR.y.projected hf).differentiable (by simp) z),
    hR.projected_deriv hf.y,hR.y.projected_deriv hf]
  simp only [Pi.add_apply]
  ring

lemma proj_op_line (hu : localForm u) (hR : Good R) (hf : Good f) (hV : Moderate V)
    (hs : CompactZ f) :
    line (proj R u.1) (proj R (op V f)) =
      line (proj R u.1) (proj (op V R) f) - 2 * line (speed R u) (proj (dy R) f) +
        line (speed R u) (deriv (proj R f)) := by
  have hq := proj_loc (val hu) hR
  have ha := hs.projected hf hR
  have hb := hs.projected hf hR.y
  have hc := hs.projected hf (hR.operator hV)
  have hh := (weak_iff hq (speed_loc hu hR)).mp (weak_proj hu hR)
  have he : line (proj R u.1) (proj R (op V f)) =
      line (proj R u.1) (proj (op V R) f) + 2 * line (proj R u.1) (deriv (proj (dy R) f)) -
      line (proj R u.1) (deriv (deriv (proj R f))) := by
    unfold line
    erw [← integral_const_mul,← integral_add (line_int hq hc) ((line_int hq hb.der).const_mul 2),
      ← integral_sub ((line_int hq hc).add ((line_int hq hb.der).const_mul 2)) (line_int hq ha.der.der)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply]
    rw [proj_op_move hR hf hV]
    ring
  rw [he,hh _ hb,hh _ ha.der]
  ring

lemma proj_normal (hR : Good R) (hn : ∀ z, proj R R z = 1) (z : ℝ) :
    proj (dy R) R z = 0 := by
  have he := congrFun (hR.projected_deriv hR) z
  rw [funext hn,deriv_const',Pi.add_apply,proj_symm R (dy R)] at he
  linarith only [he]

end Tangential.MovingTest

