module
public import Proofs.PhaseScalar.Descent

/-! Smooth division of an invariant scalar vanishing at the origin by the action. -/
@[expose] public noncomputable section
namespace Tangential.PhaseScalar
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line}
  {p q : Point} {U : Set Point} {u v w : Data} {I α β s t : ℝ} {Z : Pt}

variable {f d : Point → ℝ} {x : Pt} {j : ℝ}

def divide (f : Point → ℝ) (G : ℝ × Pt → ℝ) (p : Point) :=
  if level p = 0 then PhaseEven.quotient G (coordinates p) else f p / level p

lemma at_axis (hp : level p = 0) : place (base p) 0 = p := by
  rw [← level_zero.mp hp]
  rfl

lemma at_coordinates (x : Pt) : coordinates (place x 0) = (0,x) := by
  change (action 0,x) = _
  rw [act_zero]

variable (ho : IsOpen U) (hf : Basic U f)
  (hz : ∀ p ∈ U, level p = 0 → f p = 0) {G : ℝ × Pt → ℝ}
  (he : PhaseEven.Descent (axisSet U) (ray f) G)
include ho hf hz he

lemma divide_center (hp : p ∈ U) (h0 : level p = 0) :
    ContDiffAt ℝ ∞ (divide f G) p := by
  have hx : base p ∈ axisSet U := show place (base p) 0 ∈ U by rwa [at_axis h0]
  have ht : ContDiffAt ℝ ∞ (PhaseEven.quotient G) (coordinates p) := by
    rw [coordinates,h0]
    exact PhaseEven.smooth (he.center _ hx)
  have hb : ContinuousAt base p := by unfold base; fun_prop
  refine (ht.comp p (coordinates_smooth p)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hp,hb.eventually ((axis_open ho).mem_nhds hx)] with q hq hx'
  have hh := hf.value he (show place (base q) 0 ∈ U from hx')
  rw [at_coordinates,hz _ hx' act_zero] at hh
  simp only [divide,Function.comp_apply,PhaseEven.quotient,coordinates]
  by_cases hq' : level q = 0
  · simp [hq']
  simp only [ite_eq_right hq',hh,sub_zero,show G (level q,base q) = f q from hf.value he hq]

lemma divide_basic : Basic U (divide f G) := by
  constructor
  · intro p hp
    by_cases h0 : level p = 0
    · exact divide_center ho hf hz he hp h0
    refine ((hf.smooth _ hp).div (level_smooth p) h0).congr_of_eventuallyEq ?_
    filter_upwards [(level_smooth p).continuousAt.eventually_ne h0] with q hq
    exact ite_eq_right hq
  intro p hp t
  rw [divide,divide,level_sweep,hf.inv _ hp,coordinates,coordinates,level_sweep]
  rfl

omit he in
theorem divide_action : ∃ d, Basic U d ∧ ∀ p ∈ U, level p * d p = f p := by
  obtain ⟨G,hG⟩ := hf.descent ho
  refine ⟨_,divide_basic ho hf hz hG,fun p hp => ?_⟩
  by_cases h0 : level p = 0
  · rw [h0,zero_mul,hz _ hp h0]
  rw [divide,ite_eq_right h0,mul_div_cancel₀ _ h0]

end Tangential.PhaseScalar
