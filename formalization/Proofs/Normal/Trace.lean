module
public import Proofs.Normal.Extend

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {f r : M} {F : Field}

lemma closure_D : closure D = {p | 0 ≤ p.2} := by
  rw [show D = univ ×ˢ Ioi (0:ℝ) by ext; simp [D],
    closure_prod_eq,closure_univ,closure_Ioi]
  ext; simp

lemma pointwise {S : Set Pt} (hs : IsOpen S) {u v : Field}
    (h : u =ᵐ[μ S] v) (hu : ContinuousOn u S) (hv : ContinuousOn v S) :
    EqOn u v S :=
  Measure.eqOn_of_ae_eq h hu hv (by rw [hs.interior_eq]; exact subset_closure)

lemma Z_trace (hc : Continuous F) (he : ⇑f =ᵐ[μ D] F)
    {G : Field} (hg : Continuous G) (hh : ⇑(Z f) =ᵐ[μ D] G) (s : ℝ) : F (s,0) = 0 := by
  let A := fun p => G (p+up)
  have ha : Continuous A := hg.comp (continuous_id.add continuous_const)
  have h := (Z_ae f).symm.trans hh
  rw [EventuallyEq,ae_restrict_iff' opened.measurableSet] at h
  have ht : ∀ᵐ p ∂(volume : Measure Pt), -1 < p.2 → D.indicator ⇑f p = A p := by
    filter_upwards [(measurePreserving_add_right volume up).quasiMeasurePreserving.tendsto_ae.eventually h]
      with p hp hy
    have hD : p+up ∈ D := by change 0 < p.2 + 1; linarith
    simpa only [below,add_sub_cancel_right,A] using hp hD
  have hp : EqOn F A D := by
    apply pointwise opened _ hc.continuousOn ha.continuousOn
    refine he.symm.trans ?_
    filter_upwards [ae_restrict_of_ae ht, ae_restrict_mem opened.measurableSet] with p hv hd
    rw [← hv (lt_trans (by norm_num : (-1:ℝ) < 0) hd),indicator_of_mem hd]
  have hm : EqOn A (fun _ => 0) (univ ×ˢ Ioo (-1:ℝ) 0) := by
    have ho := isOpen_univ.prod (s:= (univ : Set ℝ)) (isOpen_Ioo (a:=(-1:ℝ)) (b:=0))
    apply pointwise ho _ ha.continuousOn continuous_const.continuousOn
    filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem ho.measurableSet] with p hv hd
    rw [← hv hd.2.1,indicator_of_notMem (not_lt.mpr hd.2.2.le : p ∉ D)]
  exact (hp.closure hc ha (show (s,0) ∈ closure D by rw [closure_D]; exact (le_refl (0:ℝ)))).trans
    (hm.closure ha continuous_const (by rw [closure_prod_eq,closure_univ,
      closure_Ioo (by norm_num : (-1:ℝ) ≠ 0)]; simp))

lemma ZeroFlux.trace (h : ZeroFlux f r) (hf : R f) (hr : R r)
    (hc : Continuous F) (he : ⇑f =ᵐ[μ D] F) (s : ℝ) : F (s,0) = 0 :=
  Z_trace hc he (view (Flat.Z f) (Flat.Z r) (Flat.Z (Xd f)) (Flat.Z (Xd r))).continuous
    (view_ae hf.der.Z h.Z (h.diff hf hr).Z) s

def face (f r : M) := view f r (Xd f) (Xd r)

lemma ZeroFlux.face_ae (h : ZeroFlux f r) (hf : R f) (hr : R r) :
    ⇑f =ᵐ[μ D] (face f r : Field) :=
  view_ae (weak_of_deriv hf.der.zero) h.weak (h.diff hf hr).weak

lemma R.face_move (hf : R f) (hr : R r) : ContDiff ℝ ∞ (move (face f r)) := by
  rw [contDiff_infty]
  intro n
  unfold face view
  change ContDiff ℝ (↑n) (fun t => move _ t)
  simp_rw [move_add,Window.translate]
  exact ((ContinuousLinearMap.contDiff _ |>.comp (hf n)).add
    (ContinuousLinearMap.contDiff _ |>.comp (hr n))).add
      ((ContinuousLinearMap.contDiff _ |>.comp (hf.more n)).add
        (ContinuousLinearMap.contDiff _ |>.comp (hr.more n)))

end Tangential.Wall.Flat
