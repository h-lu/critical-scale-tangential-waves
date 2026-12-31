module
public import Proofs.SelectStress.Coeff

/-! Uniform integrable majorants for the slow stress, its derivative and the dilation correction. -/
@[expose] public noncomputable section
namespace Tangential.SelectStress
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open WaveTubeJets PhaseBuild Tangential.Geometry CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f M V : Field} {i j : ℕ} {C B β R : ℝ}

lemma Mild.add {F G : ℝ → Field → Field} (hF : Mild g A B F) (hG : Mild g A B G) :
    Mild g A B (fun h f x => F h f x + G h f x) := by
  obtain ⟨C,hC,i,hc⟩ := hF
  obtain ⟨D,hD,j,hd⟩ := hG
  refine ⟨C+D,by positivity,max i j,?_⟩
  filter_upwards [hc,hd] with h hh ht f hf x hx
  rw [add_mul]
  have ha : 1 ≤ 1 + |x.2| := le_add_of_nonneg_right (abs_nonneg _)
  exact (abs_add_le ..).trans (add_le_add
    ((hh f hf x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (le_max_left ..)) hC.le))
    ((ht f hf x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (le_max_right ..)) hD.le)))

lemma error_bounds (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    Mild g A B (error d) ∧ Mild g A B (fun h f x => error d h f x / h) := by
  obtain ⟨C,hC,hc⟩ := errors d hl hb
  refine ⟨mild hC ?_,mild hC ?_⟩
  · filter_upwards [hc,d.valid] with h he hh f hf x using
      (he f hf x).1.trans (mul_le_of_le_one_right hC.le hh.2.1)
  filter_upwards [hc,d.valid] with h he hh f hf x using
    (he f hf x).2.trans (mul_le_of_le_one_right hC.le hh.2.1)

lemma decay (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (β : ℝ) :
    Damped g A B (sheet d β) ∧ Damped g A B (change d β) ∧
    Damped g A B (fun h f => moment (metric d h) (value d h f)) := by
  have hu := fast (value_decay d hl hb)
  have hx := fast (time_decay d hl hb 1)
  have hy := fast (normal_decay d hl hb 1)
  simp only [next_y,next_x,mixed_zero] at hx hy
  have hp := fast (speed_decay d hl hb)
  obtain ⟨hm,ht,hr⟩ := metric_bounds d B
  obtain ⟨hv,hv₁,hv₂⟩ := upper_bounds d B
  obtain ⟨he,he'⟩ := error_bounds d hl hb
  have hd := ((((hy.sq.div 2).add (hv.times hu.sq)).sub (hu.cube.div 3)).sub (hp.sq.div 2))
  have sc := scalar g A B
  have vs := vertical g A B
  have hi := ((sc 2).times hu).add (vs.times hy)
  have hk := hp.mul hi
  have hh : Mild g A B (fun h _ _ => h) := mild one_pos (by
    filter_upwards [d.valid] with h hv f _ x
    rw [abs_of_pos hv.1]
    exact hv.2.1)
  have hs : Fast g A B (sheet d β) :=
    (hm.times hd).add ((hh.mul (sc β)).times hk)
  have ha := ((ht.times hd).add ((hm.mul hv₁).times hu.sq)).add (hx.times he')
  have hl₁ := (((sc 5).mul hm).times hd).add (((sc 4).mul hm).times hp.sq)
  have hl₂ := (hm.mul (((sc 2).mul hv).add (vs.mul hv₂))).times hu.sq
  have hl₃ := (vs.mul hr).times hd
  have hw : Fast g A B (change d β) :=
    ha.add ((sc β).times (((hl₁.sub hl₂).sub hl₃).sub (hi.times he)))
  refine ⟨hs.whole ?_,hw.whole ?_,hk.whole ?_⟩
  · filter_upwards [d.valid,upper_sol d] with h hv ha f hf using (applies hv ha hf β 0).1
  · filter_upwards [d.valid,upper_sol d] with h hv ha f hf using (applies hv ha hf β 0).2.1
  filter_upwards [d.valid,upper_sol d] with h hv ha f hf using
    (reg_all (metric_smooth hv) (background_reg d h)
      ⟨reg hv (hf.smooth d.geo ha),fun _ hx => gone hv hx f⟩
      (fun x => (metric_pos hv x).ne')).2.1

end Tangential.SelectStress
