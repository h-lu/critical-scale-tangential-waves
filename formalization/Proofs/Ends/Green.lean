module
public import Proofs.Ends.Boundary

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {l : ℝ} {c : Cells} {W : Field} {v : Jet}

lemma green (h : Facts c W (2*l)) (hv : StripTest (slab l) v)
    (hc : CrestConstraint W (slab l) v) (ht : TroughConstraint W l v) :
    (∫ p in slab l, cross (c.U W) (jet (dy W)) v p) = 0 := by
  obtain ⟨K,a,b⟩ := thin l
  obtain ⟨f,hf,h₀⟩ := hc
  obtain ⟨g,hg,h₁⟩ := ht
  simp only [crestK,neg_mul,integral_neg,neg_eq_zero] at h₀
  have hL := a.pair hv.2.1.1 h.smooth.second hf h₀
  have hR := b.pair hv.2.1.1 h.smooth.second hg h₁
  have hh := (hL.sub hR).neg
  rw [sub_zero,neg_zero] at hh
  refine tendsto_nhds_unique (cut_limit (h.int_cross hv)) (hh.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos h.pos))] with e he hl
  change 0 < e at he
  have hi : IntegrableOn (v.1*dy (dy W)) (slab l) :=
    hv.2.1.1.integrable_mul (h.smooth.second.decay.on_slab l).l2
  rw [h.flux hv (cut_inside he (by linarith)),← integral_sub (a.int he hi) (b.int he hi)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [mult_val,cut_der,low,high,mul_sub]

lemma trace_constraints (hc : c.Planar) : c.TraceConstraints := by
  intro W L hw
  let l := L/2
  have he : 2*l = L := by unfold l; ring
  have h : Facts c W (2*l) := he.symm ▸ facts hc hw
  refine ⟨h.in_domain,fun v hv => ?_⟩
  exact stability h hv.1 (green h hv.1 hv.2.1 hv.2.2)

end Tangential.Ends
