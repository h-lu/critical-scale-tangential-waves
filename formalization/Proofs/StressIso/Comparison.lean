module
public import Proofs.StressIso.Stress
public import Proofs.StressIso.Operator

/-! Both entries of the Hilbert map are exactly the original R2 variations. -/
@[expose] public noncomputable section
namespace Tangential.StressGraph
open Set Filter MeasureTheory Galerkin
open scoped ContDiff Topology RealInnerProductSpace

variable {c : Cells} {T k : ℝ} {v : GraphJet} {x : H T} {f : Field}
variable (b : Frame c T) (w : D T)

lemma residual (hs : Scale T k) (hv : GraphDomain v)
    (hx : Image k x (graphOp c.upper k v)) (d : ℝ) :
    Image k (b.J (b.input w) x - (2*(T⁻¹*d)) • b.angularOp (b.input w))
      (periodResidualDerivative c.upper (angleChange w.val T) T v d) := by
  have hm := b.prod_ae (b.input w) x
  rw [b.B_val] at hm
  have hh : (b.prod (b.input w) x : Field) =ᵐ[volume.restrict (region (some T))]
      w.val * stretch k v.1.1 := hm.trans
    (EventuallyEq.rfl.mul ((b.R_ae x).symm.trans (inverse b hs hv hx)))
  have ha : (b.angularOp (b.input w) : Field) =ᵐ[volume.restrict (region (some T))] K w.val := by
    rw [b.angularOp_input]; exact D.ae _
  rw [b.J_apply,Image,angle hs b.pos]
  refine (Lp.coeFn_sub ..).trans ((((Lp.coeFn_sub ..).trans (EventuallyEq.sub hx
    ((Lp.coeFn_smul ..).trans (hh.const_smul (2:ℝ))))).sub
    ((Lp.coeFn_smul ..).trans (ha.const_smul _))).trans (.of_eq ?_))
  ext p
  simp only [K,periodResidualDerivative,hs.speed b.pos,graphOp,ddy_stretch,
    Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    liftLine,stretch_apply,inv_mul_cancel_left₀ hs.pos.ne']
  field_simp [hs.pos.ne',b.pos.ne']
  ring

lemma stress (hs : Scale T k) (hw : AxisOrbit c w.val T) (hv : GraphDomain v)
    (hx : Image k x (graphOp c.upper k v)) (d : ℝ) :
    stressDerivative c.upper (angleChange w.val T) T v d =
      T⁻¹ * (moment w * (T⁻¹*d) - 2 * ⟪b.angularOp (b.input w),b.R x⟫) := by
  rw [physical_avg hs b.pos w.good hw.cell.1 hv,real_inner_comm,b.angularOp_input,
    pair_of_ae (inverse b hs hv hx) (D.ae _)]
  rfl

lemma exact_map (hs : Scale T k) (hw : AxisOrbit c w.val T) (hv : GraphDomain v)
    (he : EvenZ v.1.1) (hx : Image k x (graphOp c.upper k v)) (d : ℝ) :
    (linear b w (d,x)).1 = stressDerivative c.upper (angleChange w.val T) T v d ∧
    Image k (linear b w (d,x)).2
      (periodResidualDerivative c.upper (angleChange w.val T) T v d) := by
  rw [linear_even b w hw.even (fixed b hs hv he hx)]
  exact ⟨(stress b w hs hw hv hx d).symm,residual b w hs hv hx d⟩

lemma pair_iff (hs : Scale T k) (hw : AxisOrbit c w.val T) (hv : GraphDomain v)
    (he : EvenZ v.1.1) (hx : Image k x (graphOp c.upper k v)) {d s : ℝ} {y : H T}
    (hy : Image k y f) :
    LinearStressPair c.upper (angleChange w.val T) T f s v d ↔ linear b w (d,x) = (s,y) := by
  obtain ⟨hr,hf⟩ := exact_map b w hs hw hv he hx d
  constructor
  · rintro ⟨_,_,hg,ht⟩
    exact Prod.ext (hr.trans ht) ((hf.congr hs hg).eq hy)
  intro h
  rw [h] at hr hf
  exact ⟨hv,he,hf.cancel hs hy,hr.symm⟩

include b in
theorem surj (hs : Scale T k) (hw : AxisOrbit c w.val T)
    (hf : L2Cell Ang f) (hp : Period f tau) (he : EvenZ f) (s : ℝ) :
    ∃ v d, LinearStressPair c.upper (angleChange w.val T) T f s v d ∧
      ∀ v' d', LinearStressPair c.upper (angleChange w.val T) T f s v' d' →
        v'.1.1 =ᵐ[volume.restrict (slab tau)] v.1.1 ∧ d' = d := by
  let y := (hf.stretch hs.pos hs.eq).toLp _
  have hy : Image k y f := MemLp.coeFn_toLp _
  have hu := ContinuousLinearMap.isUnit_iff_bijective.mp (unit b w hw)
  obtain ⟨⟨d,x⟩,hx⟩ := hu.2 (s,y)
  have hx' := (b.even_iff x).mpr (linear_fixed b w (hy.even b hs hp he) hx)
  obtain ⟨v,hv,hi,hj⟩ := realize b hs x
  have hev : EvenZ v.1.1 := by rw [hj]; exact hx'.stretch _
  refine ⟨v,d,(pair_iff b w hs hw hv hev hi hy).mpr hx,fun v' d' h' => ?_⟩
  obtain ⟨x',hi'⟩ := solve b hs h'.1
  have heq := hu.1 (((pair_iff b w hs hw h'.1 h'.2.1 hi' hy).mp h').trans hx.symm)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  exact ⟨(inverse b hs h'.1 hi').cancel hs (inverse b hs hv hi),rfl⟩

end Tangential.StressGraph
