module
public import Proofs.MovingTest.Moment

/-! Green's formula on strips and the product rule for a moving test section. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g V W : Field} {c : Cells} {u : Jet} {p : Line}

lemma pairing_eq (hu : localForm u) (hV : Moderate (potential c W)) (hf : Good f)
    (hs : CompactZ f) :
    (∫ x, pairing c W u f x) = pair u.1 (op (potential c W) f) := by
  have hx := hf.x.test hs.x
  have hy := hf.y.test hs.y
  have hxx := hf.x.x.test hs.x.x
  have hyy := hf.y.y.test hs.y.y
  have hv := (hf.mul_left hV).test (hs.left _)
  have ha := by_parts_x hu hf.x.smooth hx hxx
  have hb := by_parts_y hu hf.y.smooth hy hyy
  simp only [pairing,show ∀ x, potential c W x * u.1 x * f x =
    u.1 x * (potential c W * f) x by intro x; simp only [Pi.mul_apply]; ring]
  erw [integral_add ((hx.int (fst hu)).add (hy.int (snd hu))) (hv.int (val hu)),
    integral_add (hx.int (fst hu)) (hy.int (snd hu))]
  change pair u.2.1 (dx f) + pair u.2.2 (dy f) + pair u.1 (potential c W*f) = _
  change pair u.2.1 (dx f) = -pair u.1 (dx (dx f)) at ha
  change pair u.2.2 (dy f) = -pair u.1 (dy (dy f)) at hb
  have he : pair u.1 (op (potential c W) f) =
      pair u.1 (potential c W*f) - pair u.1 (dx (dx f)+dy (dy f)) := by
    simp only [pair,op,lap,Pi.sub_apply,mul_sub]
    exact integral_sub (hv.int (val hu)) ((hxx.add hyy).int (val hu))
  rw [he,pair_add (val hu) hxx hyy,ha,hb]
  ring

lemma op_cut (V : Field) (hf : Good f) (hp : compactLine p) :
    op V (transverse p*f) = transverse p*op V f -
      (transverse (deriv (deriv p))*f + (transverse (deriv p)*dy f + transverse (deriv p)*dy f)) := by
  have ht : ContDiff ℝ ∞ (transverse p) := hp.1.comp contDiff_snd
  ext x
  simp only [op,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,lap_mul (c2 ht) (c2 hf.smooth),
    dx_transverse,Pi.zero_apply,dy_transverse]
  rw [show lap (transverse p) = transverse (deriv (deriv p)) by
    simp only [lap,dx_transverse,dx_zero,zero_add,dy_transverse]]
  ring

lemma pair_sub (hu : OnStrips V) (hf : GrowingWeak.Test f) (hg : GrowingWeak.Test g) :
    pair V (f-g) = pair V f - pair V g := by
  simp only [pair,Pi.sub_apply,mul_sub]
  exact integral_sub (hf.int hu) (hg.int hu)

lemma pair_op (hu : localForm u) (hV : Moderate V) (hf : Good f) (hp : compactLine p) :
    pair u.1 (op V (transverse p*f)) =
    line (proj (op V f) u.1) p + 2*line (speed (dy f) u) p + line (speed f u) (deriv p) := by
  have hy := hf.y.cut hp.der
  have hh := (weak_iff (proj_loc (val hu) hf) (speed_loc hu hf)).mp (weak_proj hu hf) _ hp.der
  have hk := (weak_iff (proj_loc (val hu) hf.y)
    (speed_loc hu hf.y)).mp (weak_proj hu hf.y) _ hp
  rw [op_cut V hf hp,pair_sub (val hu) ((hf.operator hV).cut hp)
      ((hf.cut hp.der.der).add (hy.add hy)),
    pair_add (val hu) (hf.cut hp.der.der) (hy.add hy),pair_add (val hu) hy hy,
    pair_cut (val hu) (hf.operator hV) hp,pair_cut (val hu) hf hp.der.der,
    pair_cut (val hu) hf.y hp.der,hh,hk]
  ring

end Tangential.MovingTest

