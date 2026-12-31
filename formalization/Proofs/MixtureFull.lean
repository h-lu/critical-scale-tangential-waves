module
public import Proofs.Mixture.Comparison

/-! Lemma 5.1, including the full three-term budget. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory
open Mixture
variable {w : Field} {c : Cells} {μ : Measure ℝ} {z : ℝ}

lemma GaussianMoments.budget_eq (h : GaussianMoments (fun s => w (s,z)) μ) :
    Integrable budget μ ∧
    (∫ t, budget t ∂μ) =
      5/11*avg b₀ w z + (data w 1 z-11/5*data w 0 z)/125 +
      4 * (7/20*w (Real.sqrt 12,z)-radial w (Real.sqrt 12,z)) := by
  let := h.finite
  let s := Real.sqrt 12
  let u : Line := fun t => 5/11 * response b₀ t
  let v : Line := (fun t => t) - fun _ => 11/5*(1:ℝ)
  let q : Line := (fun t => 7/20*gaussian t s) - fun t => t*gaussian t s
  have h1 : Integrable u μ := (response_int h b_pos).const_mul _
  have h0 := (integrable_const (1:ℝ) (μ := μ)).const_mul (11/5)
  have h2 : Integrable v μ := h.integrable_id.sub h0
  have h3 : Integrable q μ := ((h.integrable s).const_mul _).sub (h.int_first _)
  have he : budget = u + (fun t => v t/125) + (fun t => 4*q t) := by
    ext t
    have hg : gaussian t s = Real.exp (-6*t) := by
      rw [gaussian,show s^2 = 12 from Real.sq_sqrt (by norm_num)]
      congr 1; ring
    simp only [u,v,q,Pi.add_apply,Pi.sub_apply,budget,response,b₀,hg]
    rw [show t/(9/10) = 10*t/9 by ring]
    ring
  have hv : (∫ t, v t ∂μ) = data w 1 z - 11/5*data w 0 z := by
    unfold v
    rw [integral_sub' h.integrable_id h0,integral_const_mul,data_eq,data_eq,
      h.moment_zero,h.moment_zero]
    simp
  have hq : (∫ t, q t ∂μ) = 7/20*w (s,z) - radial w (s,z) := by
    unfold q
    rw [integral_sub' ((h.integrable _).const_mul _) (h.int_first _),integral_const_mul,
      ← h.mass,← h.first]
    rfl
  rw [he]
  refine ⟨(h1.add (h2.div_const _)).add (h3.const_mul _),?_⟩
  rw [integral_add' (h1.add (h2.div_const _)) (h3.const_mul _),
    integral_add' h1 (h2.div_const _),integral_const_mul,integral_div,hv,integral_const_mul,hq,
    response_eq h b_pos]

lemma Cells.NormalizedDeficit.budget_le (hw : c.NormalizedDeficit w) (hc : c.Lines)
    (h : GaussianMoments (fun s => w (s,z)) μ) : (∫ t, budget t ∂μ) ≤ 1 := by
  rw [h.budget_eq.2]
  linarith only [ceiling hw hc z,second_term hw hc z,hw.third_term hc z]

theorem Cells.Lines.mixture (hc : c.Lines) : c.Mixture := by
  intro w hw z
  obtain ⟨μ,h⟩ := hw.moments hc z
  exact ⟨μ,h.finite,h.support,h.budget_eq.1,h.mass,hw.budget_le hc h⟩

theorem Support.normal_mixtures : ∃ c : Cells, c.Lines ∧ c.Mixture := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := exists_lines
  have hl := hc 0 0 0 0 0
  exact ⟨_,hl,hl.mixture⟩

end Tangential

