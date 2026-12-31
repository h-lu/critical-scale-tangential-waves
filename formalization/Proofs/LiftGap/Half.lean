module
public import Proofs.LiftGap.Green

/-! Uniform lower bounds with the mass measured on the transverse component alone. -/
@[expose] public noncomputable section
namespace Tangential.LiftGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation HalfGap Ends EvenGap WholeGap

variable {c : Cells} {S : Set Pt} {W X : Field} {l d : ℝ} {v w : Jet}

lemma Move.int (hv : Confined S v) (hw : Confined S w) (hu : Confined S (jet X)) (a : ℝ) :
    IntegrableOn ((w+a • jet X-v).1 * v.1) S := by
  have hh : Confined S (w+a • jet X-v) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using
      (hw.add (hu.smul a)).add (hv.smul (-1))
  exact hh.1.1.integrable_mul hv.1.1

lemma wave_half (h : Facts c W (2*l)) (he : EvenGap.Estimate (slab l) c W d) (hd : 0 < d)
    (hv : CellForm none v) (hw : CellForm none w) (ho : Orth univ (dy W) v.1)
    (hm : Move (dy W) v w) :
    d * sqMass (slab l) v.1 ≤ Q (slab l) (c.U W) w := by
  have hu := strip_of_cell h.pos h.mode.form
  have hW := h.wave.1
  have hi : Wall.L (slab l) W := (hW.normal_decay h.lines.isUpper).on_slab l |>.l2
  have hs : 0 < volume (slab l) := (slab_o l).measure_pos volume
    ⟨(0,l/2),half_pos h.pos,half_lt_self h.pos⟩
  have hv' := restrict_test isOpen_univ (slab_o l) (subset_univ _) (v:=v) ⟨hv.1,hv.2.1⟩
  have hw' := restrict_test isOpen_univ (slab_o l) (subset_univ _) (v:=w) ⟨hw.1,hw.2.1⟩
  have ho' : Orth (slab l) (dy W) v.1 := ho.mono fun _ ht _ => ht trivial
  apply eliminate_lift he hd (cube_pos (c:=c) hW hs hi)
    (hW.2.1.l2_mul hW.1.1.continuous hi) h.matched hu _ _ hv' hw'
  · exact fun a => (hm.orth ho' a).on_slab (Move.int hv'.2 hw'.2 hu.2 a)
  · exact hm.green h.matched h.smooth.high (slab_o _) hu hv hw (wave_green h hv' ho')
      (fun _ hp => wave_zero h hp)
  · apply mass_pos hs hu.2.1.1
    intro x hx
    apply h.wave.2.2.2.2 x.1 x.2
    rwa [mul_div_cancel_left₀ _ two_ne_zero]
  · exact h.qzero_of_ae hu (a:=1) (by rw [one_smul]; exact EventuallyEq.rfl)

lemma pulse_half (hc : c.Planar) (he : EvenGap.Estimate Ends.H c c.Q d) (hd : 0 < d)
    (hv : CellForm none v) (hw : CellForm none w) (ho : Orth univ (dy c.Q) v.1)
    (h : Move (dy c.Q) v w) :
    d * sqMass Ends.H v.1 ≤ Q Ends.H (c.U c.Q) w := by
  have hq := hc.2.2.2.1
  have hp := ((hq.2.1 _).mpr rfl).1
  have hW := hp.1
  have hi := (hp.l2 hc.1.isUpper).restrict (s:=Ends.H)
  have hs : 0 < volume Ends.H := H_open.measure_pos volume ⟨(0,1),show (0:ℝ) < 1 from one_pos⟩
  have ht : StrongMode none (c.U c.Q) 0 (dy c.Q) :=
    hW.dy_mode hc.1.isUpper trivial (hp.decays hc.1.isUpper)
  have hm := (hc.1.matched_iff _).mpr (Or.inr hW)
  have hf : SmoothRapid c.Q := hW.higher hc.1.isUpper
  have hz := hq.2.2.1.dy_zero (hf.smooth.differentiable (by simp))
  have hu := plane_strip ht.form
  have ho' : Orth Ends.H (dy c.Q) v.1 := ho.mono fun _ ht _ => ht trivial
  exact eliminate_lift he hd (cube_pos (c:=c) hW hs hi) (hW.2.1.l2_mul hW.1.1.continuous hi)
    hm hu (mass_pos hs hu.2.1.1 (fun x hx => hq.2.2.2.1 x.1 x.2 hx)) (plane_null hm ht hf.y hz)
    (plane_strip hv) (plane_strip hw)
    (fun a => (h.orth ho' a).half (Move.int (plane_strip hv).2 (plane_strip hw).2 hu.2 a))
    (h.green hm hf.y H_open hu hv hw (plane_green hm ht hf.y hz hv ho')
      (fun _ ha => pulse_zero hm ht hf.y hz ha))

end Tangential.LiftGap

