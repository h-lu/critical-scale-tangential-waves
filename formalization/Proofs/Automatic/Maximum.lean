module
public import Proofs.Automatic.Penalty

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {w P : Field} {r : ℝ} {z : Pt}

lemma State.wall_value (s : State S r P w) (hz : z ∈ frontier S) (hw : w z = 1) :
    P z ≤ 1 := by
  obtain ⟨f,hf,_,hd⟩ := s.dom.definer
  obtain ⟨t,ht,hpos⟩ := frequently_iff_seq_forall.mp
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).frequently
  choose x hx hh hl using fun n => s.penalize hz hw hf hd (hpos n)
  obtain ⟨y,hy,σ,hσ,hs⟩ := s.dom.compact.tendsto_subseq (fun n => subset_closure (hx n))
  have hu : Tendsto (x ∘ σ) atTop (𝓝[closure S] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall fun _ => subset_closure (hx _)⟩
  have h0 := (ht.mono_right nhdsWithin_le_nhds).comp hσ.tendsto_atTop
  have hc := (smooth_rad2 z).continuous.continuousAt.tendsto.comp hs
  have hm := (hf.smooth.continuous.continuousAt.tendsto.comp hs)
  have e : y = z := by
    have he := le_of_tendsto_of_tendsto' hc (h0.neg.mul hm) (fun _ => hh _)
    rw [neg_zero,zero_mul] at he
    exact by_contra fun h => (rad2_pos h).not_ge he
  subst y
  have hv := (s.continuous z hy).tendsto.comp hu
  have hp := (s.potential z hy).tendsto.comp hu
  have hg := (cont_lap (c2 hf.smooth)).continuousAt.tendsto.comp hs
  have he := le_of_tendsto_of_tendsto' ((hp.sub hv).mul hv)
    (((h0.mul_const 4).add ((h0.pow 2).mul hg)).const_mul (r^2)) (fun _ => hl _)
  simpa [hw,sub_nonpos] using he

lemma State.max_value (s : State S r P w) (hz : z ∈ closure S) (hw : w z = 1) : P z ≤ 1 := by
  by_cases hx : z ∈ S
  · have hh : IsLocalMax w z := by
      filter_upwards [s.dom.opened.eventually_mem hx] with y hy
      exact (s.unit y (subset_closure hy)).trans_eq hw.symm
    have he := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r)
      (lap_nonpos (s.reg hx).continuousAt hh)
    rwa [s.pde z hx,hw,mul_one,sub_nonpos] at he
  exact s.wall_value ⟨hz,fun h => hx (interior_subset h)⟩ hw

end Tangential.Wall.Automatic
