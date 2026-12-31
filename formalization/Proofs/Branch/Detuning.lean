module
public import Proofs.Branch.Response
public import Proofs.Implicit.Square

/-! The detuning as a real analytic function of the square of
the physical cosine amplitude. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin Filter
open scoped Topology
namespace Cells
def normalizer (c : Cells) := Angle.scale c.LStar 1
variable {c : Cells} (hc : c.Lines)
include hc
lemma Lines.normalizer_pos : 0 < c.normalizer := Angle.positive hc.LStar_pos _
lemma Lines.normalizer_sq : c.normalizer^2 = c.LStar/2 := by
  rw [normalizer,Angle.scale,ite_eq_right (by decide),Real.sq_sqrt (half_pos hc.LStar_pos).le]
lemma Lines.kStar_sq : c.kStar ^ 2 = c.a := Real.sq_sqrt hc.a_pos.le
end Cells

namespace Galerkin.Frame
variable {c : Cells} {b : Frame c c.LStar} {g : ℝ → H c.LStar} {p q : Line}

def detuning (b : Frame c c.LStar) (g : ℝ → H c.LStar) (x : ℝ) :=
  c.a*c.normalizer*b.tune (g (c.normalizer*x))

structure Law (b : Frame c c.LStar) (g : ℝ → H c.LStar) (d : Line) (γ : ℝ) : Prop where
  analytic : AnalyticAt ℝ d 0
  value : d 0 = -γ
  pos : 0 < γ
  data : ∀ᶠ x in 𝓝 (0:ℝ), b.detuning g x = x*d (x^2)

variable (hg : b.Branch g)
include hg

lemma Branch.derivative : HasDerivAt g (b.correct (b.tone 1)) 0 := by
  have hd := ((b.correct_analytic _).comp hg.analytic).differentiableAt.hasDerivAt
  have hh := ((hasDerivAt_id' (0:ℝ)).smul hd).const_add (b.tone 1)
  simp only [one_smul,zero_smul,zero_add,Function.comp_apply,hg.value] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [hg.root] with a ha
  exact (b.chart_iff _ _).mp ha

lemma Branch.tune_derivative (hp : c.ZEquation 0 p) (hq : c.ZEquation 4 q) :
    HasDerivAt (fun x => b.tune (g x)) (2*(-c.cubic p q/c.LStar)/c.a) 0 := by
  have hd := hg.derivative
  have hh := (b.prod.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd).clm_apply hd
  have h := ((b.modeFunc 1).hasFDerivAt.comp_hasDerivAt (0:ℝ) hh).div_const c.a
  simp only [hg.value,Function.comp_apply,b.prod_comm (b.correct _),map_add,
    b.mode_correction hp hq,← two_mul] at h
  exact h

lemma Branch.detuning_derivative (hp : c.ZEquation 0 p) (hq : c.ZEquation 4 q) :
    HasDerivAt (b.detuning g) (-c.cubic p q) 0 := by
  have hd : HasDerivAt (fun x => c.normalizer*x) c.normalizer 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul c.normalizer
  have h := hg.tune_derivative hp hq
  rw [← show c.normalizer*0 = 0 from mul_zero _] at h
  convert (h.comp (0:ℝ) hd).const_mul (c.a*c.normalizer) using 1
  · rfl
  have ht := b.pos
  have ha := b.lines.a_pos
  field_simp
  linarith only [congrArg (· * c.cubic p q) b.lines.normalizer_sq]

theorem Branch.law (hp : c.ZEquation 0 p) (hq : c.ZEquation 4 q)
    (hpos : 0 < c.cubic p q) : ∃ d, b.Law g d (c.cubic p q) := by
  have hn : AnalyticAt ℝ (fun x => c.normalizer*x) 0 :=
    analyticAt_const.mul analyticAt_id
  have hx : AnalyticAt ℝ (fun x => g (c.normalizer*x)) 0 :=
    (show AnalyticAt ℝ g (c.normalizer*0) by simpa using hg.analytic).comp hn
  have ha : AnalyticAt ℝ (b.detuning g) 0 :=
    analyticAt_const.mul ((b.tune_analytic _).comp hx)
  have ht : Tendsto (fun x => c.normalizer*x) (𝓝 (0:ℝ)) (𝓝 0) :=
    by simpa using hn.continuousAt.tendsto
  have ho : ∀ᶠ x in 𝓝 (0:ℝ), b.detuning g (-x) = -b.detuning g x := by
    filter_upwards [ht.eventually hg.half] with x hh
    rw [detuning,detuning,mul_neg,hh.2,mul_neg]
  obtain ⟨d,hd,h0,he⟩ := analytic_odd_square ha (hg.detuning_derivative hp hq) ho
  exact ⟨d,hd,h0,hpos,he⟩

end Galerkin.Frame
end Tangential
