module
public import Proofs.MovingTest.Smooth
public import Proofs.Conormal.Plane

/-! Localization of the inhomogeneous distribution to a compact subset of an arbitrary strip. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSmooth
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest Galerkin

variable {V R f g ζ : Field} {c : Cells} {η : ℝ} {u : Jet} {S : Set Pt}

lemma loc_l2 (hf : Continuous f) (hc : HasCompactSupport f) (hg : localL2 g) :
    MemLp (f*g) 2 := by
  have hb : BoundedField f := by
    obtain ⟨B,h⟩ := hc.exists_bound_of_continuous hf
    exact ⟨B,fun x _ => h x⟩
  have hi := hb.l2_mul hf (hg (tsupport f) hc)
  have he : (tsupport f).indicator (f*g) = f*g := by
    ext x
    by_cases hx : x ∈ tsupport f
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx,Pi.mul_apply,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  exact he ▸ (memLp_indicator_iff_restrict hc.isCompact.measurableSet.nullMeasurableSet).mpr hi

def load (c : Cells) (V G ζ : Field) (u : Jet) : Field :=
  (ζ*((2:ℝ) • liftLine c.upper - V))*u.1 + ζ*G -
    (dx (dx ζ)*u.1 + dy (dy ζ)*u.1) - (2:ℝ) • (dx ζ*u.2.1 + dy ζ*u.2.2)

lemma load_l2 (hc : c.Lines) (h : Reduced V R η u) (ht : Wall.Cut S ζ) :
    MemLp (load c V (MovingTest.source V R η u) ζ u) 2 := by
  have hh := (val h.form).compact
  have hu : Continuous (liftLine c.upper) := hc.isUpper.1.1.continuous.comp continuous_fst
  have hv : Continuous V := ((h.potential 0).1 ()).continuous
  exact (((loc_l2 (ht.smooth.continuous.mul ((hu.const_smul (2:ℝ)).sub hv))
    ht.compact.mul_right hh).add (loc_l2 ht.smooth.continuous ht.compact
    (localL2_cont h.smooth_source.continuous))).sub
    ((loc_l2 ht.x.x.smooth.continuous ht.x.x.compact hh).add
      (loc_l2 ht.y.y.smooth.continuous ht.y.y.compact hh))).sub
    (((loc_l2 ht.x.smooth.continuous ht.x.compact (fst h.form).compact).add
      (loc_l2 ht.y.smooth.continuous ht.y.compact (snd h.form).compact)).const_smul (2:ℝ))

lemma weak_sum (hu : localForm u) (hx : Ends.Smooth f) (hy : Ends.Smooth g) :
    Integrable ((u.2.1*f + u.1*dx f) + (u.2.2*g + u.1*dy g)) ∧
    (∫ p, ((u.2.1*f + u.1*dx f) + (u.2.2*g + u.1*dy g)) p) = 0 := by
  have hw := (weak hu).2.2.2
  have ha := (hw _ ⟨hx.reg,hx.comp,subset_univ _⟩).1
  have hb := (hw _ ⟨hy.reg,hy.comp,subset_univ _⟩).2
  rw [Measure.restrict_univ] at ha hb
  have hx1 := (GrowingWeak.Test.compact hx.reg.continuous hx.comp).int (fst hu)
  have hx2 := (GrowingWeak.Test.compact hx.dx.reg.continuous hx.dx.comp).int (val hu)
  have hy1 := (GrowingWeak.Test.compact hy.reg.continuous hy.comp).int (snd hu)
  have hy2 := (GrowingWeak.Test.compact hy.dy.reg.continuous hy.dy.comp).int (val hu)
  refine ⟨(hx1.add hx2).add (hy1.add hy2),?_⟩
  rw [integral_add' (hx1.add hx2) (hy1.add hy2),integral_add' hx1 hx2,integral_add' hy1 hy2]
  simp only [Pi.mul_apply]
  linarith only [ha,hb]

lemma local_identity (c : Cells) (h : Reduced V R η u) (ht : Wall.Cut S ζ)
    (hf : ContDiff ℝ ∞ f) :
    (∫ p, (ζ*u.1) p * A c.upper f p - load c V (MovingTest.source V R η u) ζ u p * f p) = 0 := by
  let X := dx ζ*f
  let Y := dy ζ*f
  have hx : Ends.Smooth X := ⟨ht.x.smooth.mul hf,ht.x.compact.mul_right⟩
  have hy : Ends.Smooth Y := ⟨ht.y.smooth.mul hf,ht.y.compact.mul_right⟩
  have hg := good_of_rapid (compact_rapid (ht.smooth.mul hf) (ht.compact.mul_right (f':=f)))
  have hs := of_compact (ht.compact.mul_right (f':=f))
  have h0 := h.distribution (ht.smooth.mul hf) (ht.compact.mul_right (f':=f))
  have h1 := ((hg.operator h.potential).test (hs.operator _)).int (val h.form)
  have h2 : Integrable (MovingTest.source V R η u * (ζ*f)) :=
    (h.smooth_source.continuous.mul hg.smooth.continuous).integrable_of_hasCompactSupport
      ht.compact.mul_right.mul_left
  have he := (integral_sub' h1 h2).trans (sub_eq_zero.mpr h0)
  have hz := weak_sum h.form hx hy
  have hj := integral_add' (h1.sub h2) (hz.1.smul (2:ℝ))
  have hk : (∫ x, ((u.1*op V (ζ*f) - MovingTest.source V R η u * (ζ*f)) +
      (2:ℝ) • ((u.2.1*X + u.1*dx X) + (u.2.2*Y + u.1*dy Y))) x) = 0 := by
    erw [hj,he]
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,hz.2,mul_zero,add_zero]
  refine Eq.trans ?_ hk
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [X,Y,load,A,op,lap_mul (c2 ht.smooth) (c2 hf),
    dx_mul (ht.x.smooth.differentiable (by simp)) (hf.differentiable (by simp)),
    dy_mul (ht.y.smooth.differentiable (by simp)) (hf.differentiable (by simp)),
    Pi.mul_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
  simp only [lap,Pi.add_apply]
  ring

end Tangential.GrowingSmooth

