module
public import Proofs.Ends.Interior

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {c : Cells} {W f : Field} {v : Jet} {l : ℝ} {q : Line}

lemma cut_limit (hf : IntegrableOn f (slab l)) :
    Tendsto (fun e => ∫ x in slab l, mult f (cut l e) x) (𝓝[>] 0)
      (𝓝 (∫ x in slab l, f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |f x| * 3) ?_ ?_
    (hf.abs.mul_const _) ?_
  · filter_upwards with e
    have hc : Continuous (cut l e) :=
      ((ramp_reg _).continuous.add ((ramp_reg _).continuous.comp
        (continuous_const.sub continuous_id))).sub continuous_const
    simp only [show mult f (cut l e) = _ from funext (mult_val _ _)]
    exact hf.aestronglyMeasurable.mul (hc.comp continuous_snd).aestronglyMeasurable
  · filter_upwards with e
    filter_upwards with p
    rw [mult_val,Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [cut]
    exact (abs_sub _ _).trans (by
      linarith only [abs_add_le (ramp e p.2) (ramp e (l-p.2)),ramp_abs e p.2,
        ramp_abs e (l-p.2),abs_one (α:=ℝ)])
  filter_upwards [slab_mem l] with p hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp.1),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hp.2))] with e he h₁ h₂
  change 0 < e at he
  rw [mult_val,cut,ramp_right he (by linarith),ramp_right he (by linarith)]
  ring

namespace Facts
variable (h : Facts c W (2*l))
include h
lemma smooth : Core (2*l) (dy W) := (h.wave.1.core h.lines.isUpper h.wave.2.2.1).second

lemma int_cross (hv : StripTest (slab l) v) :
    IntegrableOn (cross (c.U W) (jet (dy W)) v) (slab l) := by
  have d := doubles h.pos hv
  refine ((h.mode.form.qpair d.form h.matched).mono_set (slab_sub h.pos)).congr ?_
  filter_upwards [slab_mem l] with p hp
  obtain ⟨a,b,c⟩ := d.val (p:=p) hp
  simp only [cross,a,b,c]

lemma flux (hv : StripTest (slab l) v) (hq : Inside l q) :
    (∫ x in slab l, mult (cross (c.U W) (jet (dy W)) v) q x) =
      -(∫ x in slab l, mult (v.1*dy (dy W)) (deriv q) x) := by
  have d := doubles h.pos hv
  have x := d.form.pair.1.mul (h.smooth.first.form h.wave.2.1).pair.1
  have y := d.form.pair.2.mul (h.smooth.second.form h.wave.2.1).pair.2
  have hx := hq.x h.pos x
  have hy := hq.y h.pos y
  rw [← zero_add (-(∫ x in slab l, mult (v.1*dy (dy W)) (deriv q) x)),← hx]
  have hz : (∫ x in slab l, mult ((join h.pos v).1*dy (dy W)) (deriv q) x) =
      (∫ x in slab l, mult (v.1*dy (dy W)) (deriv q) x) := by
    refine integral_congr_ae ?_
    filter_upwards [slab_mem l] with p hp
    simp only [mult_val,Pi.mul_apply,(d.val (p:=p) hp).1]
  erw [← hz,← hy,← integral_add (hq.int (x.derL1.mono_set (slab_sub h.pos)))
    (hq.int (y.derL1.mono_set (slab_sub h.pos)))]
  refine integral_congr_ae ?_
  filter_upwards [slab_mem l] with p hp
  obtain ⟨a,b,k⟩ := d.val (p:=p) hp
  have he : 2*c.U W p*dy W p = dx (dx (dy W)) p + dy (dy (dy W)) p :=
    (h.wave.1.lap_dy_eq h.lines.isUpper p).symm
  simp only [mult_val,Pi.add_apply,Pi.mul_apply,cross,jet,a,b,k,he]
  ring
end Facts

end Tangential.Ends
