module
public import Proofs.HalfGap.Plane

/-! Orthogonal coercivity on both types of half-cell, away from the line limit. -/
@[expose] public noncomputable section
namespace Tangential.HalfGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap
open Ends Deformation

variable {S : Set Pt} {c : Cells} {W : Field} {d l : ℝ} {v : Jet}

lemma cube_pos (hw : PositiveCell c.upper W) (hs : 0 < volume S) (hi : Wall.L S W) :
    0 < moment S W W := by
  have hj := hw.2.1.l2_mul hw.1.1.continuous hi
  have h0 : Function.support (fun x => W x * (W*W) x) = univ :=
    eq_univ_of_forall fun x => (mul_pos (hw.2.2 _) (mul_pos (hw.2.2 _) (hw.2.2 _))).ne'
  change 0 < ∫ x in S, (W*(W*W)) x
  erw [integral_pos_iff_support_of_nonneg
    (fun x => (mul_pos (hw.2.2 x) (mul_pos (hw.2.2 x) (hw.2.2 x))).le) (hi.integrable_mul hj)]
  change 0 < volume.restrict S (Function.support (fun x => W x * (W*W) x))
  rwa [h0,Measure.restrict_apply_univ]

lemma mass_pos {f : Field} (hs : 0 < volume S) (hi : Wall.L S f) (hp : ∀ x ∈ S, f x < 0) :
    0 < sqMass S f := by
  have hh : S ⊆ Function.support (fun x => f x^2) :=
    fun x hx => pow_ne_zero _ (hp x hx).ne
  rw [sqMass,integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hi.integrable_sq]
  exact lt_of_lt_of_le (by rwa [Measure.restrict_apply_self] : 0 < volume.restrict S S) (measure_mono hh)

lemma wave (h : Facts c W (2*l)) (he : EvenGap.Estimate (slab l) c W d) (hd : 0 < d)
    (hv : StripTest (slab l) v) (ho : Orth (slab l) (dy W) v.1) :
    d * sqMass (slab l) v.1 ≤ Q (slab l) (c.U W) v := by
  have hu := strip_of_cell h.pos h.mode.form
  have hw := h.wave.1
  have hi : Wall.L (slab l) W := (hw.normal_decay h.lines.isUpper).on_slab l |>.l2
  have hs : 0 < volume (slab l) := (slab_o l).measure_pos volume
    ⟨(0,l/2),half_pos h.pos,half_lt_self h.pos⟩
  apply eliminate he hd (cube_pos (c:=c) hw hs hi) (hw.2.1.l2_mul hw.1.1.continuous hi)
    h.matched hu _ _ hv _ (wave_green h hv ho)
  · apply mass_pos hs hu.2.1.1
    intro p hp
    apply h.wave.2.2.2.2 p.1 p.2
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  · exact h.qzero_of_ae hu (a:=1) (by rw [one_smul]; exact EventuallyEq.rfl)
  · exact ho.on_slab (hu.2.1.1.integrable_mul hv.2.1.1)

lemma pulse (hc : c.Planar) (he : EvenGap.Estimate Ends.H c c.Q d) (hd : 0 < d)
    (hv : CellForm none v) (ho : Orth Ends.H (dy c.Q) v.1) :
    d * sqMass Ends.H v.1 ≤ Q Ends.H (c.U c.Q) v := by
  have hq := hc.2.2.2.1
  have hp := ((hq.2.1 _).mpr rfl).1
  have hw := hp.1
  have hi := (hp.l2 hc.1.isUpper).restrict (s:=Ends.H)
  have hs : 0 < volume Ends.H := H_open.measure_pos volume ⟨(0,1),show (0:ℝ) < 1 from one_pos⟩
  have ht : StrongMode none (c.U c.Q) 0 (dy c.Q) :=
    hw.dy_mode hc.1.isUpper trivial (hp.decays hc.1.isUpper)
  have hm := (hc.1.matched_iff _).mpr (Or.inr hw)
  have hf : SmoothRapid c.Q := hw.higher hc.1.isUpper
  have hz := hq.2.2.1.dy_zero (hf.smooth.differentiable (by simp))
  have hu := plane_strip ht.form
  exact eliminate he hd (cube_pos (c:=c) hw hs hi) (hw.2.1.l2_mul hw.1.1.continuous hi)
    hm hu (mass_pos hs hu.2.1.1 (fun p hx => hq.2.2.2.1 p.1 p.2 hx)) (plane_null hm ht hf.y hz)
    (plane_strip hv) (ho.half (hu.2.1.1.integrable_mul (plane_strip hv).2.1.1))
    (plane_green hm ht hf.y hz hv ho)

end Tangential.HalfGap

