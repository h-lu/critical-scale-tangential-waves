module
public import Proofs.Normal.Algebra

public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {O S : Set Pt} {n : ℕ} {f g φ : Field}

lemma Horizontal.weak (h : Horizontal O n f) (hO : IsOpen O) :
    W (side_open hO) (1,0) f (dx f) := by
  apply TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
  · exact (h.cont.mono (side_sub O)).locallyIntegrableOn (side_open hO).measurableSet
  · exact (h.next.cont.mono (side_sub O)).locallyIntegrableOn (side_open hO).measurableSet
  intro p hp
  have he := h.base.2.deriv (side_sub O hp)
  have hh := HasDerivAt.comp_const_add (f:=fun s => f (s,p.2)) p.1 0
    (f':=dx f p) (by simpa only [add_zero] using he)
  change HasDerivAt (fun t : ℝ => f (p + t • ((1,0):Pt))) _ _
  change HasDerivAt (fun t : ℝ => f (p.1+t*1,p.2+t*0)) _ _
  simpa only [mul_one,mul_zero,add_zero] using! hh

lemma test_dx (h : testOn S φ) : testOn S (dx φ) := by
  refine ⟨dx_smooth h.1,Trace.compact_x (h.1.of_le (by simp)) h.2.1,
    (closure_mono ?_).trans ((tsupport_fderiv_subset ℝ).trans h.2.2)⟩
  intro p hp hz
  apply hp
  rw [dx_eq (h.1.differentiable (by simp) _),show fderiv ℝ φ p = 0 from hz,zero_apply]

lemma test_dy (h : testOn S φ) : testOn S (dy φ) := by
  refine ⟨dy_smooth h.1,Trace.compact_y (h.1.of_le (by simp)) h.2.1,
    (closure_mono ?_).trans ((tsupport_fderiv_subset ℝ).trans h.2.2)⟩
  intro p hp hz
  apply hp
  rw [dy_eq (h.1.differentiable (by simp) _),show fderiv ℝ φ p = 0 from hz,zero_apply]

lemma ibp_x {hs : IsOpen S} (h : W hs (1,0) f g) (hp : testOn S φ) :
    (∫ p in S, g p*φ p) = -(∫ p in S, f p*dx φ p) := by
  simpa only [dx_eq (hp.1.differentiable (by simp) _)] using
    (w_iff hs h.locallyIntegrableOn h.locallyIntegrableOn_deriv).mp h _ hp

lemma ibp_y {hs : IsOpen S} (h : W hs (0,1) f g) (hp : testOn S φ) :
    (∫ p in S, g p*φ p) = -(∫ p in S, f p*dy φ p) := by
  simpa only [dy_eq (hp.1.differentiable (by simp) _)] using
    (w_iff hs h.locallyIntegrableOn h.locallyIntegrableOn_deriv).mp h _ hp

lemma weak_commute {hs : IsOpen S} (hf : W hs (1,0) f (dx f)) (hg : W hs (1,0) g (dx g))
    (hy : W hs (0,1) f g) : W hs (0,1) (dx f) (dx g) := by
  apply (w_iff hs hf.locallyIntegrableOn_deriv hg.locallyIntegrableOn_deriv).mpr
  intro φ h
  simp only [← dy_eq (h.1.differentiable (by simp) _)]
  rw [ibp_x hg h,ibp_y hy (test_dx h),ibp_x hf (test_dy h),commute (c2 h.1)]

end Tangential.Wall.Flat
