module
public import Proofs.DeformGap.Blocks

/-! A common pair of scalar linear constraints for every deformation parameter on the pulse and the waves. -/
@[expose] public noncomputable section
namespace Tangential.DeformGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap WholeGap Deformation

variable {c : Cells} {Z W : Field} {l d η ε : ℝ}

lemma wave_bound (h : Facts c W (2*l)) (he : EvenGap.Estimate (slab l) c W d) (hd : 0 < d)
    (hz : Frame (dy W) Z) : OrthBound (slab (2*l)) Z (c.U W) d := by
  have hs : slab l ⊆ slab (2*l) := fun p hp => ⟨hp.1,hp.2.trans (by linarith [h.pos])⟩
  have hh (v : Jet) (hv : StripTest (slab (2*l)) v) (ho : Orth univ (dy W) v.1) :
      0 ≤ ∫ p in slab l, cost d (c.U W) v p := by
    have ht := restrict_test (slab_o _) (slab_o _) hs hv
    rw [integral_cost (ht.2.int_density h.matched) ht.2.1.integrable_mass]
    exact sub_nonneg.mpr (HalfGap.wave h he hd ht (ho.mono (fun _ hz _ => hz trivial)))
  intro v hv ho
  have hi := orth_of_frame hz ho
  have h1 := hh v hv hi
  have hb (p : Pt) : dy W p = -1 * dy W (R (2*l) p) := by
    have hx := congrFun h.mode.allowed.2 (p.1,-p.2)
    simp only [shift,h.odd] at hx
    simp only [R,sub_eq_neg_add,hx,neg_one_mul,neg_neg]
  have ht := test_reverse hv
  have h2 := hh _ ht (back_orth hi hb)
  rw [← sub_nonneg,← integral_cost (hv.2.int_density h.matched) hv.2.1.integrable_mass,
    slab_integral (int_res h.matched hv.2)]
  simp_rw [cost_reverse (reflect_eq h.sym h.per) v]
  rw [integral_add ((int_res h.matched hv.2).mono_set hs) ((int_res h.matched ht.2).mono_set hs)]
  exact add_nonneg h1 h2

lemma pulse_bound (hc : c.Planar) (he : EvenGap.Estimate Ends.H c c.Q d) (hd : 0 < d)
    (hz : Frame (dy c.Q) Z) : OrthBound univ Z (c.U c.Q) d := by
  have hh := WholeGap.pulse hc (fun _ hv ho => HalfGap.pulse hc he hd hv ho)
  exact fun v hv ho => hh v ⟨hv.1,hv.2,trivial⟩ (orth_of_frame hz ho)

theorem pairs (hc : c.Planar) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧
      (∀ {Z η}, Frame (dy c.Q) Z → η ∈ Icc (0:ℝ) 1 → RealDoubleRank univ Z (c.U c.Q) η a) ∧
      ∀ {W T Z η}, Wave c.upper W T → c.stress W 0 ≤ c.HStar-ε →
        Frame (dy W) Z → η ∈ Icc (0:ℝ) 1 → RealDoubleRank (slab T) Z (c.U W) η a := by
  obtain ⟨d,hd,hq,hw⟩ := estimates hc hε
  refine ⟨d/2,half_pos hd,fun {Z η} hz hη => double_rank ?_ hz.unit (pulse_rank hc hq)
    (pulse_bound hc hq hd hz) hd hη,fun {W T Z η} h hs hz hη => ?_⟩
  · exact (hc.1.matched_iff _).mpr (Or.inr ((hc.2.2.2.1.2.1 _).mpr rfl).1.1)
  · have h' : Wave c.upper W (2*(T/2)) := by rwa [mul_div_cancel₀ _ two_ne_zero]
    have hf := facts hc h'
    have ht := hw h' hs
    rw [← mul_div_cancel₀ T two_ne_zero]
    exact double_rank hf.matched hz.unit (wave_rank hf ht) (wave_bound hf ht hd hz) hd hη

end Tangential.DeformGap

