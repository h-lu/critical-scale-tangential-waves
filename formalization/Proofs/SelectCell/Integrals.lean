module
public import Proofs.SelectCell.Point

/-! Frozen normal integrals and their fifth-power scaling. This applies to zero and to every matched cell. -/
@[expose] public noncomputable section
namespace Tangential.SelectCell
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

def kinetic (W : Field) (t : ℝ) := ∫ s : ℝ, dy W (s,t)^2

lemma scaled_int (hr : 0 < r) (f : Line) :
    (∫ s, r^6 * f (r*s)) = r^5 * ∫ s, f s := by
  rw [integral_const_mul,Measure.integral_comp_mul_left f,abs_inv,abs_of_pos hr,smul_eq_mul]
  field_simp

lemma conserved (hc : c.Lines) (hw : Matched (c.U W)) (t : ℝ) :
    c.stress W t = c.stress W 0 := by
  rcases (hc.matched_iff W).mp hw with rfl|hu
  · simp [Cells.stress]
  exact hc.stress_constant W hu t

lemma density_int (hc : c.Lines) (hw : Matched (c.U W)) (t : ℝ) :
    Integrable (fun s => stressDensity c.upper W (s,t)) ∧
    Integrable (fun s : ℝ => dy W (s,t)^2) := by
  rcases (hc.matched_iff W).mp hw with rfl|hu
  · simp [stressDensity]
  exact ⟨(hu.density_decay hc.isUpper).slice t,(hu.normals hc.isUpper).2.2.1.sq.slice t⟩

lemma frozen_int (hc : c.Lines) (hw : Matched (c.U W)) (hr : 0 < r) (t β : ℝ) :
    (∫ s : ℝ, β * (5 * (r^6 * stressDensity c.upper W (r*s,t)) +
      4 * (r^6 * dy W (r*s,t)^2))) =
      β * (5 * (r^5 * c.stress W 0) + 4 * (r^5 * kinetic W t)) := by
  let F : Line := fun s => stressDensity c.upper W (s,t)
  let G : Line := fun s => dy W (s,t)^2
  have he (s : ℝ) : β * (5 * (r^6 * F (r*s)) + 4 * (r^6 * G (r*s))) =
      r^6 * (β * (5*F (r*s)+4*G (r*s))) := by ring
  obtain ⟨hf,hg⟩ := density_int hc hw t
  change (∫ s : ℝ, β * (5 * (r^6 * F (r*s)) + 4 * (r^6 * G (r*s)))) = _
  simp_rw [he]
  rw [scaled_int hr (fun s => β * (5*F s + 4*G s)),integral_const_mul,
    integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]
  change r^5 * (β * (5*c.stress W t + 4*kinetic W t)) = _
  rw [conserved hc hw]
  ring

lemma integrate {F : ℝ → Field → Field} {l : Line}
    (hs : g.SequenceBound A B L U) (hd : Damped g A B F)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f → ContDiff ℝ ∞ (F h f))
    (hp : ∀ s : ℝ, Tendsto (sample A L U Y F t s) atTop (𝓝 (l s))) :
    Tendsto (fun n => sumLine (F (L n) (data A L U n)) (Y n / L n+t)) atTop (𝓝 (∫ s, l s)) := by
  obtain ⟨a,C,ha,hC,hc⟩ := hd
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((exp_abs_int ha).const_mul C) (Eventually.of_forall hp)
  · filter_upwards [hs.1.eventually hm,bound_data hs] with n hn hf using
      ((hn _ hf).continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  filter_upwards [hs.1.eventually hc,bound_data hs] with n hn hf
  filter_upwards with s
  rw [Real.norm_eq_abs]
  exact hn _ hf (Y n / L n+t,s)


namespace Zoom
variable (w : Zoom d B L U Y y W)
include w

lemma read_limit :
    Tendsto (fun n => read d 0 (L n) (data A L U n) (Y n)) atTop
      (𝓝 (scale g y ^ 5 * c.stress W 0)) := by
  have hm : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f → ContDiff ℝ ∞ (sheet d 0 h f) := by
    filter_upwards [d.valid,upper_sol d] with h hh ha f hf using (applies hh ha hf 0 0).1.smooth
  have he := integrate w.seq (decay d w.loc w.pos 0).1 hm (w.sheet_point 0)
  simp only [cellPoint,mul_zero,add_zero] at he
  rw [scaled_int (scale_pos d.geo y) (fun s => stressDensity c.upper W (s,0))] at he
  exact he

lemma rate_limit (t : ℝ) :
    Tendsto (fun n => SelectStress.rate d (drift g y) (L n) (data A L U n) (Y n + L n*t)) atTop
      (𝓝 (drift g y * (5 * (scale g y^5 * c.stress W 0) +
        4 * (scale g y^5 * kinetic W (scale g y*t))))) := by
  have hm : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ContDiff ℝ ∞ (change d (drift g y) h f) := by
    filter_upwards [d.valid,upper_sol d] with h hh ha f hf using
      (applies hh ha hf _ 0).2.1.smooth
  have he := integrate w.seq (decay d w.loc w.pos (drift g y)).2.1 hm (w.change_point t)
  simp only [cellPoint] at he
  rw [frozen_int d.act.lines w.matched (scale_pos d.geo y)] at he
  apply he.congr'
  filter_upwards [w.seq.1.eventually d.valid] with n hn
  rw [SelectStress.rate,add_div,mul_div_cancel_left₀ _ hn.1.ne']

end Zoom
end Tangential.SelectCell
