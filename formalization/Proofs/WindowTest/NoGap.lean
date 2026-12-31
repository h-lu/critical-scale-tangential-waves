module
public import Proofs.WindowTest.Residual

/-! A fixed inner cutoff retains mass and contradicts a positive frozen gap. -/
@[expose] public noncomputable section
namespace Tangential.WindowTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall TubeMeasure
open scoped RealInnerProductSpace

open Blowup
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B h a C δ y t k : ℝ}
  {H : Steps} {X : ℕ → Pt} {U : Solutions} {u f φ V W ψ : Field}

open PowerWindow
variable {q : Line} {M T : ℝ}


lemma nested {S : ℝ} {r : Line} (hs : Guard 1 S M r)
    (ht : Guard 1 T M q) (hT : 4*S ≤ T) (x : ℝ) : |r x| ≤ |q x| := by
  by_cases hx : x ∈ PowerWindow.span 1 S
  · have hb : |x| ≤ S := by simpa [PowerWindow.span,abs_le] using hx
    rw [ht.one x (by linarith),abs_one]
    exact hs.bound _
  rw [(hs.off x hx).eq_of_nhds,Pi.zero_apply,abs_zero]
  exact abs_nonneg _

lemma square_int (hs : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun p => f p ^ 2) := by
  simp_rw [sq]
  exact (hs.mul hs).integrable_of_hasCompactSupport hc.mul_right

lemma survives (hf : Null V f) (hg : ∀ T ≥ 1, Guard 1 T M (mask 1 T)) :
    ∃ m > 0, ∀ᶠ T in atTop, m ≤ square (tensor (mask 1 T) (mask 1 T)*f) := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hf.ne
  let S := 4*(|p.1|+|p.2|)+1
  have hS : 1 ≤ S := le_add_of_nonneg_left (by positivity)
  let r := mask 1 S
  have hr : Guard 1 S M r := hg S hS
  have hs := tensor_test hr.reg hr.reg
  have hn : (tensor r r*f) p ≠ 0 := by
    have h₁ : |p.1| ≤ 1*S/4 := by unfold S; linarith [abs_nonneg p.2]
    have h₂ : |p.2| ≤ 1*S/4 := by unfold S; linarith [abs_nonneg p.1]
    simpa only [Pi.mul_apply,tensor,hr.one _ h₁,hr.one _ h₂,one_mul] using
      (show f p ≠ 0 from hp)
  have hcont := hs.1.continuous.mul hf.reg.continuous
  refine ⟨square (tensor r r*f),integral_pos_of_integrable_nonneg_ne_zero (hcont.pow 2)
    (square_int hcont hs.2.1.mul_right) (fun _ => sq_nonneg _) (pow_ne_zero 2 hn),?_⟩
  filter_upwards [eventually_ge_atTop (4*S),eventually_ge_atTop (1:ℝ)] with T ht hT
  have hq := hg T hT
  have h := tensor_test hq.reg hq.reg
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (square_int (h.1.continuous.mul hf.reg.continuous) h.2.1.mul_right) ?_
  filter_upwards with z
  rw [← sq_abs,← sq_abs ((tensor (mask 1 T) (mask 1 T)*f) z)]
  simp only [Pi.mul_apply,tensor,abs_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul (nested hr hq ht _) (nested hr hq ht _) (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg _)) 2

theorem no_gap (hc : c.Lines) (hu : Matched V) (hne : V ≠ liftLine c.upper)
    (hd : 0 < δ) : ¬ Gap V δ := by
  intro h
  obtain ⟨f,hf⟩ := jacobi hc hu hne
  obtain ⟨M,hM,hg⟩ := guards one_pos
  obtain ⟨C,hC⟩ := residual_bound hf hM hg
  obtain ⟨m,hm,hh⟩ := survives hf hg
  have hl : Tendsto (fun T => C / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨T,hT,he,ht⟩ := ((eventually_ge_atTop (1:ℝ)).and (hh.and
    (hl.eventually (gt_mem_nhds (show 0 < δ^2*m by positivity))))).exists
  have hr := tensor_test (hg T hT).reg (hg T hT).reg
  exact ht.not_ge ((mul_le_mul_of_nonneg_left he (sq_nonneg δ)).trans
    ((h _ (hr.1.mul hf.reg) hr.2.1.mul_right).trans (hC T hT)))

end Tangential.WindowTest
