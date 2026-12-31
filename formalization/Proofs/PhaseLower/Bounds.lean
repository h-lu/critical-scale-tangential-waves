module
public import Proofs.PhaseLower.Barrier

/-! Growth and confinement estimates at every fixed interface point. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild

variable {g : Geometry} {c : Cells} {F A : ℝ → Field} {P : Line}
  {I t y s C M R : ℝ} {u v V : Field} {x : Pt}
  
lemma bounded (hu : ContDiff ℝ 2 u) (he : ∀ x, lap u x = 2 * V x * u x)
    (hC : 0 < C) (hg : ∀ x, |u x| ≤ C * exp (1/2 * |x.1|))
    (hv : ∀ x, R ≤ |x.1| → 1 ≤ 2 * V x) : BoundedField u := by
  let M := C * exp (1/2*R)
  have hm : 0 ≤ M := by unfold M; positivity
  have hb (x) (hx : M < |u x|) : 1 ≤ 2 * V x := by
    apply hv
    by_contra! h
    exact hx.not_ge ((hg x).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith)) hC.le))
  refine ⟨M,fun x _ => abs_le.mpr ⟨neg_le.mp ?_,?_⟩⟩
  · exact upper (u:=-u) hu.neg (V:=V) (C:=C)
      (fun z => by rw [lap_neg,Pi.neg_apply,he,Pi.neg_apply,mul_neg])
      (fun z => (neg_le_abs _).trans (hg z)) hm
      (fun z h => hb z (h.trans_le (neg_le_abs _))) x
  exact upper hu he (fun z => (le_abs_self _).trans (hg z)) hm
    (fun z h => hb z (h.trans_le (le_abs_self _))) x

lemma confines (hc : c.Lines) (hg : g.Admissible) (y : ℝ) :
    ∃ R : ℝ, ∀ s, R ≤ |s| → 1 ≤ 2 * g.B₀ c.lower y s := by
  obtain ⟨d,hd⟩ := hc.lower_confines.lower
  have hp := third_pos (hg.pos y)
  have ha := twoThirds_pos (hg.pos y)
  refine ⟨((twoThirds (g.κ y))⁻¹ + d)/third (g.κ y),fun s hs => ?_⟩
  have hh := hd (third (g.κ y)*s)
  rw [abs_mul,abs_of_pos hp] at hh
  have hl : (twoThirds (g.κ y))⁻¹ ≤ 2*c.lower (third (g.κ y)*s) := by
    linarith [(div_le_iff₀ hp).mp hs]
  rw [Geometry.B₀,mul_comm (twoThirds _),← mul_assoc]
  exact (inv_le_iff_one_le_mul₀ ha).mp hl

lemma growth (hu : g.LowerCorrection c u) :
    ∃ C : ℝ, 0 < C ∧ ∀ y s, |u (y,s)| ≤ C * exp (1/2*|s|) := by
  obtain ⟨N,C,hC,hb⟩ := hu.2.1
  obtain ⟨D,hD,hd⟩ := Wall.Expansion.weight (by norm_num : (0:ℝ) < 1/2) N
  refine ⟨C*D,by positivity,fun y s => (hb y s).trans ?_⟩
  have he := hd s
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm _ D] at he
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he hC.le

end Tangential.PhaseLower
