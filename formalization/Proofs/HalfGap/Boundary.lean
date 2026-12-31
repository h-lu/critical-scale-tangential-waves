module
public import Proofs.HalfGap.Orthogonal

/-! Vanishing Green boundary terms on a half-period for fields perpendicular on almost every section. -/
@[expose] public noncomputable section
namespace Tangential.HalfGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap
open Ends Deformation

variable {f u W : Field} {l t K : ℝ} {d : ℝ → Line} {v : Jet} {c : Cells}

lemma thin_pair (hd : Thin t K d) (hu : Wall.L (slab l) u) (hf : SmoothRapid f)
    (ht : ∀ s, f (s,t) = 0) (ho : Orth (slab l) f u) :
    Tendsto (fun e => ∫ p in slab l, Ends.mult (u*dy f) (d e) p) (𝓝[>] 0) (𝓝 0) := by
  have hg := hf.divided t
  have hi := hu.integrable_mul (hg.y.decay.on_slab l).l2
  apply (thin_zero hd hi).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  have h1 := hd.int he (hu.integrable_mul (hf.y.decay.on_slab _).l2)
  have h2 := hd.int he (hu.integrable_mul (hg.decay.on_slab _).l2)
  have he' : Ends.mult (u*divided f t) (d e) = Ends.mult (divided f t) (d e) * u := by
    ext p; simp only [mult_val,Pi.mul_apply]; ring
  have h0 : (∫ p in slab l, Ends.mult (u*divided f t) (d e) p) = 0 := by
    rw [he'] at h2 ⊢
    exact (ho.divided hf ht _).on_slab h2
  rw [← sub_zero (∫ p in slab l, Ends.mult (u*dy f) (d e) p),← h0,← integral_sub h1 h2]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.mul_apply,mult_val,divided_deriv hf t p]
  ring

lemma wave_green (h : Facts c W (2*l)) (hv : StripTest (slab l) v)
    (ho : Orth (slab l) (dy W) v.1) :
    (∫ p in slab l, cross (c.U W) (jet (dy W)) v p) = 0 := by
  obtain ⟨K,a,b⟩ := thin l
  have hf : SmoothRapid (dy W) := h.smooth.high
  have hL := thin_pair a hv.2.1.1 hf h.crest ho
  have hR := thin_pair b hv.2.1.1 hf (fun s => by simpa using h.trough s) ho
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

end Tangential.HalfGap

