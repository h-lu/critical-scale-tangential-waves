module
public import Proofs.ModeSize.Maximum

/-! A uniform fraction of a mode's supremum is retained on a physical ball of radius proportional to h. -/
@[expose] public noncomputable section
namespace Tangential.ModeSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeDecay ModePeak TubeMeasure ForcedPeak

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H J : Steps} {U F : Solutions}


open Automatic

lemma ball_bound (hg : g.Admissible) (hh : 0 < h) (hd : 0 < d) (hC : 0 < C)
    (hD : 0 < D) (hs : ModeChart.Near g h D 2) (m : Homogeneous g h V f)
    (hw : Walls g h V d C) (ho : Outer g h f 1) (hn : ∃ x ∈ g.Ω, f x ≠ 0) :
    ∃ x, ∀ y ∈ Metric.closedBall x (fraction (C*(1+(C/d+D)))*h),
      y ∈ g.Ω ∧ g.supNorm f / 4 ≤ |f y| := by
  obtain ⟨p,hp,hb,ht,hf⟩ := maximum hg hh hd m hw ho hn
  obtain ⟨P⟩ := Layer.patch_exists hg
  let K := C*(1+(C/d+D))
  let x := chart g h p
  have hk : 0 < K := by unfold K; positivity
  have hx : 0 < |f x| := hf.symm ▸ sup_pos hg m.smooth hn
  have hi (w : Pt) (hw' : ‖w‖ ≤ 2) :
      Blowup.move x h w ∈ g.Ω ∧ |V (Blowup.move x h w)| ≤ K ∧
      P.φ*f =ᶠ[𝓝 (Blowup.move x h w)] f := by
    have hz : dist (Blowup.move x h w) x ≤ h*2 := by
      rw [Blowup.move,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_abs,abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left hw' hh.le
    obtain ⟨q,hq,eq,_,hy⟩ := hs p ht _ hz
    have he : q ∈ cover g h := core_mem hg hq _
    change chart g h q = Blowup.move x h w at eq
    rw [← eq]
    refine ⟨zone_subset hg (maps hg he),(hw.upper _ he).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC.le),ModePeak.germ P he f⟩
    linarith only [hb,hy,abs_sub_abs_le_abs_sub q.2 p.2]
  let u := (f x)⁻¹ • Blowup.lens x h (P.φ*f)
  have hl := (P.mul_smooth m.smooth).smooth
  have he : u 0 = 1 := by
    have hz := (ModePeak.germ P hp f).eq_of_nhds
    simpa only [u,Pi.smul_apply,smul_eq_mul,Blowup.lens,Function.comp_apply,Blowup.move,
      smul_zero,add_zero,x,hz] using inv_mul_cancel₀ (abs_pos.mp hx)
  have hu : ∀ w : Pt, ‖w‖ ≤ 2 → |u w| ≤ 1 ∧ |lap u w| ≤ K+1 := by
    intro w hw'
    obtain ⟨hy,hv,he⟩ := hi w hw'
    have hb : |(f x)⁻¹ * f (Blowup.move x h w)| ≤ 1 := by
      apply divide hx
      rw [mul_one]
      exact (ForcedPeak.upper hg m.smooth _ (subset_closure hy)).trans_eq hf.symm
    have ha := m.eq _ hy
    rw [TubeLap.op] at ha
    have eq : h^2*lap f (Blowup.move x h w) = V (Blowup.move x h w)*f (Blowup.move x h w) := by
      linarith only [ha]
    unfold u
    rw [lap_smul,Blowup.lens_lap (c2 hl)]
    simp only [Pi.smul_apply,smul_eq_mul,
      Blowup.lens,Function.comp_apply,he.eq_of_nhds,local_lap he,eq]
    rw [mul_left_comm _ (V _),abs_mul (V _)]
    exact ⟨hb,(mul_le_mul hv hb (abs_nonneg _) hk.le).trans (by linarith)⟩
  have hh' := high_value (u:=u) hk ((Blowup.lens_smooth hl x h).const_smul (f x)⁻¹)
    (by rw [he];norm_num) hu
  refine ⟨x,fun y hy => ?_⟩
  let w := h⁻¹ • (y-x)
  have hw' : ‖w‖ ≤ fraction K := by
    rw [show w = _ from rfl,plant_norm hh,div_le_iff₀ hh]
    exact Metric.mem_closedBall.mp hy
  have hy' := hh' w hw'
  have ha := hi w (hw'.trans (by linarith [fraction_lt hk]))
  have eq : Blowup.move x h w = y := by rw [Blowup.move,show w = _ from rfl,
    smul_inv_smul₀ hh.ne',add_sub_cancel]
  change 1/4 ≤ (f x)⁻¹ * (P.φ*f) (Blowup.move x h w) at hy'
  rw [eq] at ha hy'
  rw [ha.2.2.eq_of_nhds] at hy'
  have hr := hy'.trans (le_abs_self _)
  rw [abs_mul,abs_inv,le_inv_mul_iff₀ hx] at hr
  exact ⟨ha.1,(show g.supNorm f / 4 = |f x| * (1/4) by rw [← hf]; unfold x; ring).trans_le hr⟩

end Tangential.ModeSize
