module
public import Proofs.SelectStress.Bounds

/-! Polynomial control of the trace derivatives, including the true slow tangential derivative. -/
@[expose] public noncomputable section
namespace Tangential.SelectStress
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f M V : Field} {i j : ℕ} {C B β R : ℝ}

open Wall.Expansion

lemma trace_mild {T : ℝ → Field} (ht : Series δ T) (hd : 0 < δ) :
    Mild g A B (fun h _ => T h ∘ slow h) := by
  obtain ⟨C,hC,i,hc⟩ := ht.order
  have hl : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  refine ⟨C,hC,i,?_⟩
  filter_upwards [hc,hl.eventually (ge_mem_nhds hd),self_mem_nhdsWithin] with h he hh hp f _ x hx
  apply he
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hx
  have he' := (mul_le_of_le_one_right (sqrt_nonneg _) hx).trans hh
  rw [← mul_assoc,mul_self_sqrt (show (0:ℝ) ≤ h from le_of_lt hp)] at he'
  exact he'

lemma slow_dx (d : Built g c A I₀) (hh : 0 < h) (x : Pt) :
    dx (background d h) x / h = dx (d.coeff.T h) (slow h x) := by
  rw [background,time_change,mul_div_cancel_left₀ _ hh.ne']

lemma upper_bounds (d : Built g c A I₀) (B : ℝ) :
    Mild g A B (fun h _ => background d h) ∧
    Mild g A B (fun h _ x => dx (background d h) x / h) ∧
    Mild g A B (fun h _ => dy (background d h)) := by
  have ht := d.coeff.trace
  refine ⟨trace_mild ht.series.series ht.radius,?_,trace_mild ht.series.y.series ht.radius⟩
  obtain ⟨C,hC,i,hc⟩ := trace_mild (B:=B) (g:=g) (A:=A) ht.series.x.series ht.radius
  refine ⟨C,hC,i,?_⟩
  filter_upwards [hc,d.valid] with h hh hv f hf x hx
  rw [slow_dx d hv.1]
  exact hh f hf x hx

lemma tangential_metric (d : Built g c A I₀) :
    ∃ C > 0, ∀ h, d.Valid h → ∀ x, |dx (metric d h) x / h| ≤ C*√h := by
  obtain ⟨C,hC,hc⟩ := CylPath.two_bounds (SectionCut.curvature_reg d.geo)
  obtain ⟨K,hK,hk⟩ := CylPath.two_bounds (CylPath.pulse_reg d)
  refine ⟨C*K,by positivity,fun h hh x => ?_⟩
  change |dy (CylPath.met d h 1) x.swap / h| ≤ _
  rw [(CylPath.derivatives d hh.1 1 x.swap).2,one_mul,
    mul_right_comm (deriv _ _) h,← mul_assoc, mul_div_cancel_right₀ _ hh.1.ne',
    abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_mul,mul_comm (√h)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hc _).2 (hk _).1 (abs_nonneg _) hC.le)
    (sqrt_nonneg _)

lemma metric_bounds (d : Built g c A I₀) (B : ℝ) :
    Mild g A B (fun h _ => metric d h) ∧
    Mild g A B (fun h _ x => dx (metric d h) x / h) ∧
    Mild g A B (fun h _ => dy (metric d h)) := by
  obtain ⟨C,hC,hc⟩ := tangential_metric d
  refine ⟨mild (show (0:ℝ) < 2 by norm_num) ?_,mild hC ?_,mild one_pos ?_⟩
  · filter_upwards [moderate d,d.valid] with h he hv _ _ x
    rw [abs_of_pos (metric_pos hv x)]
    exact (he x).1.2
  · filter_upwards [d.valid] with h hv _ _ x using
      (hc h hv x).trans (mul_le_of_le_one_right hC.le (sqrt_le_one.mpr hv.2.1))
  filter_upwards [moderate d] with h he _ _ x using (he x).2.2

def error (d : Built g c A I₀) (h : ℝ) (f : Field) :=
  force (metric d h) (background d h) (value d h f)

lemma errors (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ x, |error d h f x| ≤ C*h ∧ |error d h f x / h| ≤ C*h := by
  obtain ⟨C,hC,hc⟩ := residual_bound d hl hb 2
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,d.valid,exact_residual d] with h he hh ht f hf x
  rw [error,ht,abs_div,abs_of_pos hh.1,div_le_iff₀ hh.1,mul_assoc,← sq]
  exact ⟨(he _ hf _).trans (mul_le_mul_of_nonneg_left (sq_le hh.1.le hh.2.1) hC.le),he _ hf _⟩

end Tangential.SelectStress
