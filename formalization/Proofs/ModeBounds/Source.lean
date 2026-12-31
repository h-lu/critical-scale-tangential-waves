module
public import Proofs.ModeBounds.Moments

/-! A uniform pointwise bound on the forcing of the physical equation on each fast window. -/
@[expose] public noncomputable section
namespace Tangential.ModeBounds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource TubeWeak ReflectLift Rates ModeDecay
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s : ℝ} {f r R V : Field}
  {l : Steps} {F G H U T W : Solutions} {A : ℝ → Field} {cell : Cells}

variable {L M N : ℝ} {w : Deformation.Double}

lemma rhs_bound {p : Pt} (m : ClassicalMode g h R V η w f) (hη : η ∈ Icc (0:ℝ) 1)
    (u : Readout g a C L) (hL : 0 < L) (e : Bundle g h R V a C)
    (hM : 0 < M) (hf : WindowBound g h f p.1 M) :
    |rhs g h R V f p| ≤ 12*L*C * M * exp (-a*|p.2|) := by
  obtain ⟨h₁,h₂⟩ := both m hη u e hM hf
  have hr := TubeLap.base m.setup
  have hx := hf p.1 (left_mem_Icc.mpr (le_add_of_nonneg_right m.setup.pos.le))
  have hp := (u m.setup e.section_est.base hr e.section_est.base hM hx).1
  have hq := (u m.setup e.section_est.base (hr.action m.setup m.potential)
    e.section_est.action hM hx).2
  have hd := (abs_sub _ _).trans (add_le_add h₂ hq)
  unfold rhs
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul (g.projected h R f p.1),abs_mul (_ - _) _]
  exact (add_le_add (add_le_add (mul_le_mul h₁ (e.section_est.velocity p)
    (abs_nonneg _) (by positivity)) (mul_le_mul hp (e.section_est.action p)
    (abs_nonneg _) (by positivity))) (mul_le_mul hd (e.section_est.base p)
    (abs_nonneg _) (by positivity))).trans_eq (by ring)

def Source (g : Geometry) (h : ℝ) (V f : Field) (a K : ℝ) :=
  ∀ p ∈ cover g h, ∀ M > 0, WindowBound g h f p.1 M →
    |TubeLap.op h V f (chart g h p)| ≤ K * M * exp (-a*|p.2|)

theorem uniform_source (hg : g.Admissible) (ha : 0 < a) (hC : 0 < C) :
    ∃ K > 0, ∀ {h R V η w f}, ClassicalMode g h R V η w f → η ∈ Icc (0:ℝ) 1 →
      Bundle g h R V a C → Source g h V f a K := by
  obtain ⟨d,hd,hb⟩ := factor_lower hg
  obtain ⟨L,hL,hu⟩ := readout hg ha hC
  refine ⟨12*L*C/d^2,by positivity,?_⟩
  intro h R V η w f m hη e p hp M hM hf
  have he := congrArg abs (m.inner_equation hp)
  rw [abs_mul,abs_pow,abs_of_pos (factor_pos hg hp),abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hη.2)] at he
  have ht := (mul_le_of_le_one_left (abs_nonneg (rhs g h R V f p))
    (show 1-η ≤ 1 by linarith only [hη.1])).trans (rhs_bound m hη hu hL e hM hf)
  have hz := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (hb h p hp) 2)
    (abs_nonneg (TubeLap.op h V f (chart g h p)))).trans (he.trans_le ht)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hd),mul_comm]
  exact hz

end Tangential.ModeBounds
