module
public import Proofs.PhaseLine.Integrate

/-! Uniform estimates of normal integrals on the closed disk, with all derivatives. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLine
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseBuild PhaseOrbit PhaseInterior
open PhaseDecay hiding wave

open PhaseBound PhaseWindow
variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a R : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v : Data} {p : Point} {f : Profile}

variable {V W : ℝ → Data} {d : Built g c A I}

def summed (V : ℝ → Data) : ℝ → Point → ℝ := fun t => total (V t)
def sliced (v : Point) (V : ℝ → Data) : ℝ → Data := fun t => step v (V t)

structure Uniform (U : Set Point) (I : ℝ) (n : ℕ) (V : ℝ → Data) : Prop where
  cover : zone I ⊆ U
  family : ∀ᶠ t in 𝓝[>] (0:ℝ), Family U (V t)
  decay : Rapid (PhaseWindow.window I) n (fields V)

namespace Uniform
variable (h : Uniform U I n V)
include h

lemma next (v : Point) : Uniform U I n (sliced v V) := by
  refine ⟨h.cover,h.family.mono (fun _ ht => ht.next v),
    (h.decay.next (v.1,v.2.1,0,v.2.2)).congr ?_⟩
  filter_upwards [h.family] with t ht x hx
  filter_upwards [param.continuous.continuousAt.eventually
    (ht.opened.mem_nhds (h.cover (param_mem hx)))] with y hy
  have hd := (PhaseJoint.smoothAt ht hy y.2.2.1).differentiableAt (by simp)
  change fderiv ℝ (write (V t)) y _ = step v (V t) (param y) y.2.2.1
  rw [write,fderiv_comp y hd (split.differentiable _),split.fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ (Function.uncurry (V t)) (split y) (v,0) = _
  rw [PhaseJoint.direction ht (z:=split y) hy]
  simp only [PhaseJoint.dir,zero_smul,add_zero]
  rfl

lemma size : Rate (PhaseWindow.disk I) n 0 (summed V) := by
  obtain ⟨C,hC,hb⟩ := h.decay.base (-1)
  let w := fun s : ℝ => exp (-1 * |s|)
  refine ⟨C*(|∫ s, w s|+1),by positivity,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with t ht hp p hq
  have hn := show 0 < t from hp
  have hh : ∀ s, ‖V t p s‖ ≤ (C*t^n) * w s := by
    intro s
    rw [Real.norm_eq_abs]
    exact (ht (p.1,p.2.1,s,p.2.2) hq).trans_eq (by
      change C * (w s * t^n) = _
      ring)
  have hi := norm_integral_le_of_norm_le ((exp_abs_int one_pos).const_mul (C*t^n))
    (Eventually.of_forall hh)
  rw [integral_const_mul] at hi
  rw [summed,total,← Real.norm_eq_abs,weight,zero_mul,exp_zero,one_mul,mul_right_comm]
  exact hi.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (lt_add_one _).le) (by positivity))

theorem bound : Bounded (PhaseWindow.disk I) n (summed V) := by
  intro m
  induction m generalizing V with
  | zero =>
    refine ⟨?_,h.size⟩
    filter_upwards [h.family] with t ht p hp
    exact total_reg ht.param (h.cover hp)
  | succ m ih =>
    refine ⟨ih h,fun v => (ih (h.next v)).congr ?_⟩
    filter_upwards [h.family] with t ht p hp
    filter_upwards [ht.opened.mem_nhds (h.cover hp)] with q hq
    exact (total_step ht.param hq v).symm

end Uniform

end Tangential.PhaseLine
