module
public import Proofs.Ends.Restrict

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Galerkin
variable {l : ℝ} {c : Cells} {W : Field} {v : Jet}

lemma stability (h : Facts c W (2*l)) (hv : StripTest (slab l) v)
    (he : (∫ p in slab l, cross (c.U W) (jet (dy W)) v p) = 0) :
    0 ≤ cellQ (some l) (c.U W) v ∧ (cellQ (some l) (c.U W) v = 0 ↔
      ∃ a : ℝ, v.1 =ᵐ[volume.restrict (slab l)] a • dy W) := by
  let t : Option ℝ := some (2*l)
  let p := restricted W (2*l)
  let u := join h.pos v
  have d : Doubles l v u := doubles h.pos hv
  have hc : energy t (c.U W) p u = 0 := (h.restrict_energy d).trans he
  let a := -pair t u.1 (W*W) / pair t p.1 (W*W)
  have ho : pair t (a • p + u).1 (W*W) = 0 := by
    change pair t (a • p.1 + u.1) _ = _
    rw [pair_add (h.form.l2.const_smul a) d.form.l2 (h.var.norms h.lines).2,pair_smul,
      show a * _ = _ from div_mul_cancel₀ _ h.pairing,neg_add_cancel]
  have hh := (h.form.smul a).add d.form
  have hq : cellQ t (c.U W) (a • p + u) = 2 * cellQ (some l) (c.U W) v := by
    rw [cellQ_linear h.matched h.form d.form,h.qzero,hc,d.q h.matched h.sym h.per]
    ring
  refine ⟨?_,?_,fun ⟨_,ha⟩ => h.qzero_of_ae hv ha⟩
  · have hh' := h.var.second _ hh
    erw [ho,hq] at hh'
    exact nonneg_of_mul_nonneg_right (show 0 ≤ 2 * cellQ (some l) (c.U W) v from
      nonneg_of_mul_nonneg_right (by linarith only [hh']) h.var.pos) zero_lt_two
  intro hz
  rw [hz,mul_zero] at hq
  obtain ⟨g,hg,ha⟩ := stabilized h.lines h.var hh hq ho
  obtain ⟨b,rfl⟩ := (h.kernel g).mp hg
  refine ⟨b-a,?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono (slab_sub h.pos) (le_refl volume)) ha,
    slab_mem l] with x hx hm
  change a * (restricted W (2*l)).1 x + u.1 x = b * dy W x at hx
  rw [h.restrict_val (p:=x) hm,(d.val (p:=x) hm).1] at hx
  change v.1 x = (b-a)*dy W x
  linarith only [hx]

end Tangential.Ends
