module
public import Proofs.LiftGap.Algebra

/-! The mixed form of the translated null mode has zero contribution at the half-cell ends. -/
@[expose] public noncomputable section
namespace Tangential.LiftGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation HalfGap Ends EvenGap WholeGap

variable {c : Cells} {S : Set Pt} {X U W : Field} {p : Line} {l : ℝ} {v w : Jet}

lemma cut_probe (h : SmoothRapid X) (hp : compactLine p) :
    DeformTest.Probe none (transverse p*X) ∧ CellForm none (jet (transverse p*X)) := by
  have hf := MovingTest.smooth_product (MovingTest.transverse_growth hp) h
  have hc := (Transverse.regular_good (MovingTest.good_of_rapid h)).cut hp
  exact ⟨⟨hf.smooth,hc.2.1,hf.decay.bound,hf.x.decay.bound,hf.y.decay.bound⟩,hc⟩

lemma cross_congr (hv : WeakJet univ v) (hw : WeakJet univ w) (he : v.1 = w.1)
    (u : Jet) (U : Field) : cross U u v =ᵐ[volume] cross U u w := by
  have hv' := weak_jet_iff.mp hv
  have hw' := weak_jet_iff.mp hw
  have hx : v.2.1 =ᵐ[volume] w.2.1 := by
    simpa using (hv'.1.congr_ae (EventuallyEq.of_eq he)).ae_eq hw'.1
  have hy : v.2.2 =ᵐ[volume] w.2.2 := by
    simpa using (hv'.2.congr_ae (EventuallyEq.of_eq he)).ae_eq hw'.2
  filter_upwards [hx,hy] with x h1 h2
  rw [cross,cross,he,h1,h2]

lemma Move.green (he : Move X v w) (hu : Matched U) (hx : SmoothRapid X)
    (ho : IsOpen S) (ht : StripTest S (jet X))
    (hv : CellForm none v) (hw : CellForm none w)
    (h1 : (∫ t in S, cross U (jet X) v t) = 0)
    (h2 : ∀ p, compactLine p → (∫ t in S, cross U (jet X) (jet (transverse p*X)) t) = 0) :
    (∫ t in S, cross U (jet X) w t) = 0 := by
  obtain ⟨p,hp,hq⟩ := he
  have hk := (cut_probe hx hp).2
  have ha := cross_congr hw.1 (hv.1.add hk.1) hq (jet X) U
  have hb : cross U (jet X) (v+jet (transverse p*X)) =
      cross U (jet X) v + cross U (jet X) (jet (transverse p*X)) := by
    ext t
    simp only [cross,Prod.snd_add,Prod.fst_add,Pi.add_apply]
    ring
  have i1 := integrable_cross ht.2 (restrict_test isOpen_univ ho (subset_univ _)
    (v:=v) ⟨hv.1,hv.2.1⟩).2 hu
  have i2 := integrable_cross ht.2 (restrict_test isOpen_univ ho (subset_univ _)
    (v:=jet (transverse p*X)) ⟨hk.1,hk.2.1⟩).2 hu
  rw [integral_congr_ae (ae_restrict_of_ae ha),hb,integral_add' i1 i2,h1,h2 p hp,add_zero]

lemma wave_zero (h : Facts c W (2*l)) (hp : compactLine p) :
    (∫ x in slab l, cross (c.U W) (jet (dy W)) (jet (transverse p*dy W)) x) = 0 := by
  have hs : SmoothRapid (dy W) := h.smooth.high
  rw [DeformTest.green h.lines h.wave.1 h.pos (cut_probe hs hp).1]
  have ht : ∀ s, dy W (s,l) = 0 := fun s => by simpa using h.trough s
  simp only [sectionInt,Pi.mul_apply,ht,h.crest,mul_zero,integral_zero,sub_zero]

lemma pulse_zero (hu : Matched U) (hm : StrongMode none U 0 X)
    (hf : SmoothRapid X) (ht : ∀ s, X (s,0) = 0) (hp : compactLine p) :
    (∫ x in Ends.H, cross U (jet X) (jet (transverse p*X)) x) = 0 := by
  apply from_flux hu hm (cut_probe hf hp).2
  obtain ⟨K,h,_⟩ := thin 1
  have hg := MovingTest.smooth_product (MovingTest.transverse_growth hp) (hf.divided 0)
  have hi := ((hg.decay.prod hf.y.decay).on_slab 1).integrable
  apply (thin_zero h (l:=1) hi).congr
  intro e
  apply integral_congr_ae
  filter_upwards with x
  have he := mul_divided 0 hf x.1 x.2
  rw [ht,sub_zero,sub_zero] at he
  simp only [jet,Pi.mul_apply,mult_val]
  rw [← show x.2 * divided X 0 x = X x from he]
  ring

end Tangential.LiftGap

