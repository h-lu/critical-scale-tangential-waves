module
public import Proofs.PhaseEven.Division

/-! Hadamard division at the axis in the presence of arbitrary auxiliary parameters. -/
@[expose] public noncomputable section
namespace Tangential.PhaseEven
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {p : E} {x : ℝ × E} {f g : ℝ × E → ℝ} {t s : ℝ} {n : ℕ}

lemma on_segment (h : ContDiffAt ℝ ∞ f (0,p)) (n : ℕ) :
    ∃ V ∈ 𝓝 ((0:ℝ),p), IsOpen V ∧
      ∀ z ∈ V, ∀ a ∈ Icc (0:ℝ) 1, ContDiffAt ℝ (n+1) f (a*z.1,z.2) := by
  have hh := (h.of_le (show (n:ℕ∞ω)+1 ≤ ∞ by simp)).eventually (by simp)
  have he : ∀ᶠ z : ℝ × E in 𝓝 (0,p), ∀ a ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ (n+1) f (a*z.1,z.2) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a _ => ?_
    let S := fun z : (ℝ × E) × ℝ => (z.2*z.1.1,z.1.2)
    have hc : Continuous S := by unfold S; fun_prop
    exact (hc.tendsto ((0,p),a)).eventually (by simpa [S] using hh)
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp he
  exact ⟨V,ho.mem_nhds hv,ho,fun _ hz => hV hz⟩

theorem smooth (h : ContDiffAt ℝ ∞ f (0,p)) : ContDiffAt ℝ ∞ (quotient f) (0,p) := by
  apply contDiffAt_infty.mpr
  intro n
  obtain ⟨V,hV,ho,hv⟩ := on_segment h n
  let H := fun z : ℝ × E => fun t : ℝ => partial₁ f (t*z.1,z.2)
  have hd : ContDiffOn ℝ (n:ℕ∞) (Function.uncurry H) (V ×ˢ Icc 0 1) := by
    intro z hz
    have hg := (hv z.1 hz.1 z.2 hz.2).fderiv_right (m:=(n:ℕ∞)) (by simp)
    exact ((hg.comp z (f:=fun z : (ℝ × E) × ℝ => (z.2*z.1.1,z.1.2))
      (by fun_prop)).clm_apply (contDiffAt_const (c:=((1:ℝ),(0:E))))).contDiffWithinAt
  have hi := ContDiffOn.parametric_integral (f:=H) (μ:=volume)
    ho isCompact_Icc Ioc_subset_Icc_self hd measure_Ioc_lt_top.ne
  refine (hi.contDiffAt hV).congr_of_eventuallyEq ?_
  filter_upwards [hV] with z hz
  exact segment (fun a ha => (hv z hz a ha).of_le (by simp))

lemma smooth_off (ht : x.1 ≠ 0) (hf : ContDiffAt ℝ ∞ f x)
    (h0 : ContDiffAt ℝ ∞ f (0,x.2)) : ContDiffAt ℝ ∞ (quotient f) x := by
  have h := hf.sub (h0.comp x (f:=fun y : ℝ × E => ((0:ℝ),y.2)) (by fun_prop))
  refine (h.div contDiffAt_fst ht).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds ht)] with y hy
  rw [quotient,ite_eq_right hy]
  rfl

end Tangential.PhaseEven
