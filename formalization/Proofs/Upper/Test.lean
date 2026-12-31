module
public import Proofs.Upper.Strict

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u w V F : Field} {h : ℝ} {g : Geometry}

lemma Domain.integrable_cont (d : Domain S) (hu : ContinuousOn u (closure S)) :
    IntegrableOn u S :=
  (hu.integrableOn_compact d.compact).mono_set subset_closure

lemma Domain.integral_positive (d : Domain S) (hs : S.Nonempty)
    (hu : ContinuousOn u (closure S)) (hp : ∀ x ∈ S, 0 < u x) : 0 < ∫ x in S, u x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (d.integrable_cont hu)).mpr
  · exact lt_of_lt_of_le (d.opened.measure_pos volume hs) (measure_mono
      (fun x hx => ⟨(hp x hx).ne',hx⟩))
  filter_upwards [ae_restrict_mem d.opened.measurableSet] with x hx using (hp x hx).le

lemma Domain.form_test (d : Domain S) (hw : HOne S (jet w)) (he : equation S (jet w) F)
    (hc : ContinuousOn w (closure S)) (hf : ContinuousOn F (closure S))
    (hv : ContinuousOn V (closure S)) (α : ℝ) :
    form S α V (jet w) = ∫ x in S, (α*F x + V x * w x)*w x := by
  have hx := hw.2.2.1.integrable_sq
  have hy := hw.2.2.2.integrable_sq
  have h₁ : Integrable (fun x => α*((jet w).2.1 x ^ 2 + (jet w).2.2 x ^ 2)) (volume.restrict S) :=
    (hx.add hy).const_mul _
  have h₂ : Integrable (fun x => V x * (jet w).1 x ^ 2) (volume.restrict S) :=
    d.integrable_cont (hv.mul (hc.pow 2))
  have h₃ : Integrable (fun x => α*(F x * (jet w).1 x)) (volume.restrict S) :=
    (d.integrable_cont (hf.mul hc)).const_mul _
  have hh := he _ hw
  simp only [← sq] at hh
  rw [form,integral_add h₁ h₂,integral_const_mul,integral_add hx hy,hh,
    ← integral_const_mul,← integral_add h₃ h₂]
  apply integral_congr_ae
  filter_upwards with x
  change α*(F x*w x)+V x*w x^2 = _
  ring

open Tangential.Geometry

def deficit_load (g : Geometry) (h : ℝ) (u w : Field) : Field :=
  fun x => (-w x^2 - g.potential h u x*w x)/h^2

lemma load_eq {A : ℝ → Field} (hg : g.Admissible)
    (ha : g.Solution h (A h)) (hu : g.Solution h u) :
    HOne g.Ω (jet (deficit A h u)) ∧
      equation g.Ω (jet (deficit A h u)) (deficit_load g h u (deficit A h u)) := by
  have hw := deficit_solution hg ha hu
  have hc := hw.2.1.1.continuousOn
  apply (domain hg).classical_weak hw.2.1 hw.2.2.1
    (((hc.pow 2).neg.sub ((hu.potential_smooth hg).continuousOn.mul hc)).div_const _)
  intro x hx
  have ht := hw.2.2.2 _ hx
  have hh := hu.1
  have hr : g.potential h u x = 2*g.Bh A h x-2*deficit A h u x := by
    rw [potential,Bh,deficit]
    ring
  unfold Geometry.residual at ht
  change -lap _ x = deficit_load g h u (deficit A h u) x
  rw [deficit_load,hr,eq_div_iff (by positivity : h^2 ≠ 0)]
  linarith only [ht]

end Tangential.Wall
