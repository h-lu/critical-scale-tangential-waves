module
public import Proofs.Ends.Band

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {l T t : ℝ} {u : Field} {S : Set Pt}

lemma slice_sq (hu : NormalDecay u) (t : ℝ) : MemLp (fun s => u (s,t)) 2 :=
  (memLp_two_iff_integrable_sq (hu.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mpr
    (hu.sq.slice _)

lemma envelope (hu : NormalDecay u) : ∃ f : Line, MemLp f 2 ∧ ∀ p : Pt, |u p| ≤ f p.1 := by
  obtain ⟨C,_,hC⟩ := hu.2 1 one_pos
  let f : Line := fun s => C * Real.exp (-1 * |s|)
  refine ⟨f,?_,fun p => hC () p⟩
  have hi := (exp_abs_int (b:=2) (by norm_num)).const_mul (C^2)
  rw [memLp_two_iff_integrable_sq (show Continuous f by unfold f; fun_prop).aestronglyMeasurable]
  refine hi.congr (Eventually.of_forall fun s => ?_)
  simp only [f,mul_pow,← Real.exp_nat_mul]
  norm_num

lemma core_trace (hu : Core T u) (l t : ℝ) :
    ZTrace (slab l) u t (fun s => u (s,t)) := by
  obtain ⟨f,hf,hb⟩ := envelope hu.second.decay
  let w := u-liftLine (fun s => u (s,t))
  have hi := slice_sq hu.decay t
  refine ⟨hi,?_⟩
  have hb' (e : ℝ) (he : 0 < e) :
      sqMass (band (slab l) t e) w / e ≤ 2 * e^2 * (∫ s, f s ^ 2) := by
    have hh : MemLp w 2 (volume.restrict (band (slab l) t e)) :=
      ((hu.decay.on_slab l).l2.mono_measure
        (Measure.restrict_mono (show band (slab l) t e ⊆ slab l from fun _ h => h.1) le_rfl)).sub
        (band_lift hi _ _ _)
    refine (band_bound (slab_o l).measurableSet he (hf.const_mul e) hh ?_).trans_eq ?_
    · intro p hp
      have he' := line_dist_le (B:=f p.1) (g:=fun y => u (p.1,y)) (h:=fun y => dy u (p.1,y))
        (fun y => slice_y hu.diff (p.1,y)) (fun y => hb (p.1,y)) p.2 t
      have h0 : 0 ≤ f p.1 := (abs_nonneg _).trans (hb p)
      rw [mul_comm e]
      exact he'.trans (mul_le_mul_of_nonneg_left hp.2.le h0)
    simp only [mul_pow,integral_const_mul,mul_assoc]
  have ht : Tendsto (fun e : ℝ => 2 * e^2 * (∫ s, f s ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(2:ℝ))).mul ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).pow 2)).mul_const (∫ s, f s ^ 2)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin] with e he using div_nonneg (mass_pos _ _) (le_of_lt he)
  exact eventually_mem_nhdsWithin.mono fun e he => hb' _ he

namespace Facts
variable {c : Cells} {W : Field}
lemma in_domain (h : Facts c W (2*l)) :
    StripTest (slab l) (jet (dy W)) ∧ CrestConstraint W (slab l) (jet (dy W)) ∧
      TroughConstraint W l (jet (dy W)) := by
  have ht : ∀ s, dy W (s,l) = 0 := by simpa using h.trough
  refine ⟨strip_of_cell h.pos h.mode.form,⟨_,core_trace h.smooth l 0,?_⟩,
    ⟨_,core_trace h.smooth l l,?_⟩⟩
  · simp [h.crest]
  simp [ht]
end Facts

end Tangential.Ends
