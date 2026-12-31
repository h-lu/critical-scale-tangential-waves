module
public import Proofs.Conormal.Strip

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends
variable {c : Cells} {U W φ f : Field} {l a : ℝ} {S : Set Pt} {v : Jet}

lemma integral_y (hl : 0 < l) (h : Smooth f) :
    (∫ p in slab l, dy f p) = ∫ s, f (s,l) - f (s,0) := by
  have hi : IntegrableOn (dy f) (slab l) := h.dy.reg.continuous.integrable_of_hasCompactSupport h.dy.comp
  rw [IntegrableOn,slab_layer,layer_meas] at hi
  rw [slab_layer,layer_meas,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with s hs
  have hh : IntervalIntegrable (fun z => dy f (s,z)) volume 0 l := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hs
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun z => f (s,z))
    (fun z _ => slice_y (h.reg.differentiable (by simp)) (s,z)) hh
  rw [intervalIntegral.integral_of_le hl.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at he
  exact he

lemma classical (hl : 0 < l) (hf : ContDiff ℝ ∞ f) (he : SlowJacobi U f) (ht : Smooth φ) :
    StripPairing U (slab l) (jet f) φ = ∫ s, dy f (s,l)*φ (s,l) - dy f (s,0)*φ (s,0) := by
  have hx : Smooth (dx f*φ) := ⟨(dx_smooth hf).mul ht.reg,ht.comp.mul_left⟩
  have hy : Smooth (dy f*φ) := ⟨(dy_smooth hf).mul ht.reg,ht.comp.mul_left⟩
  have hi : IntegrableOn (dx (dx f*φ)) (slab l) :=
    hx.dx.reg.continuous.integrable_of_hasCompactSupport hx.dx.comp
  have hj : IntegrableOn (dy (dy f*φ)) (slab l) :=
    hy.dy.reg.continuous.integrable_of_hasCompactSupport hy.dy.comp
  have hz := region_dx_zero (t:=some l) (hx.reg.differentiable (by simp))
    (hx.reg.continuous.integrable_of_hasCompactSupport hx.comp) hi
  rw [region] at hz
  erw [← show (∫ p in slab l, dy (dy f*φ) p) = _ from integral_y hl hy,
    ← zero_add (∫ p in slab l, dy (dy f*φ) p),← hz,← integral_add hi hj]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hd := ht.reg.differentiable (by simp)
  dsimp only
  rw [dx_mul ((dx_smooth hf).differentiable (by simp)) hd,
    dy_mul ((dy_smooth hf).differentiable (by simp)) hd]
  have h := he.eq p
  simp only [lap,Pi.add_apply,Pi.mul_apply,jet] at h ⊢
  linear_combination φ p * h

lemma Change.pairing (h : Change c W (2*l) f a) (ht : Smooth φ) :
    StripPairing (c.U W) (slab l) (jet (physicalVariation W f a)) φ =
      a*l * ∫ s, kEnd W l s * φ (s,l) := by
  rw [classical h.base.pos h.smooth h.jacobi ht,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [h.slope_right,h.slope_left,zero_mul,sub_zero,mul_assoc]

lemma test_int (hv : StripTest S v) (hu : Continuous U) (ht : Smooth φ) :
    IntegrableOn (cross U v (jet φ)) S := by
  have h : MemLp (fun x => 2*U x*φ x) 2 (volume.restrict S) :=
    ((continuous_const.mul hu).mul ht.reg.continuous).memLp_of_hasCompactSupport ht.comp.mul_left
  refine (((ht.dx.int hv.2.1.2.1).add (ht.dy.int hv.2.1.2.2)).add
    (hv.2.1.1.integrable_mul h)).congr ?_
  filter_upwards with p
  simp only [Pi.add_apply,Pi.mul_apply,cross,jet]; ring

lemma pairing_add (hv : StripTest S v) {w : Jet} (hw : StripTest S w)
    (hu : Continuous U) (ht : Smooth φ) (r : ℝ) :
    StripPairing U S (v + r • w) φ = StripPairing U S v φ + r * StripPairing U S w φ := by
  change (∫ p in S, cross U (v+r • w) (jet φ) p) = (∫ p in S, cross U v (jet φ) p) +
    r * (∫ p in S, cross U w (jet φ) p)
  rw [← integral_const_mul,← integral_add (test_int hv hu ht) ((test_int hw hu ht).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp [cross]; ring

end Tangential.Conormal
