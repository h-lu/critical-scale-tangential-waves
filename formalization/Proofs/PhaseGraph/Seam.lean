module
public import Proofs.PhaseGraph.Continuity

/-! On the positive real ray the chosen angular representative tends to zero. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} 
  {Z : Pt} {j α θ s t T r : ℝ} {x y : H c.LStar} {W : Field}
open PhaseDisk

variable (b : Frame c c.LStar) (h : ActionData c F P)

lemma ray (hj : 0 < j) :
    Tendsto angle (𝓝 (polar j 0)) (𝓝 0) := by
  have ht : Continuous (fun Z : Pt => (⟨Z.1,Z.2⟩:ℂ)) := by
    have he : (fun Z : Pt => (⟨Z.1,Z.2⟩:ℂ)) =
        fun Z => (Z.1 : ℂ) + Z.2 * Complex.I := by
      funext Z; apply Complex.ext <;> simp
    rw [he]
    fun_prop
  have hz : (⟨(polar j 0).1,(polar j 0).2⟩:ℂ) = ↑(√(2*j)) := by
    apply Complex.ext <;> simp [polar]
  have hp : 0 < √(2*j) := by positivity
  have hv := ht.tendsto (polar j 0)
  rw [hz] at hv
  have hc := Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl
    (show 0 < ((√(2*j):ℝ):ℂ).re from hp)))
  have he := hc.tendsto.comp hv
  rw [Complex.arg_ofReal_of_nonneg hp.le] at he
  exact he

include h in
lemma approach_center (hj : j ∈ Ioo 0 c.jMax) :
    Tendsto (disk b) (𝓝 (polar j 0)) (𝓝 (center b j)) := by
  have hv := (act_analytic (polar j 0)).continuousAt.tendsto
  rw [act_eq hj.1.le] at hv
  have hy := (center_analytic b h hj).continuousAt.tendsto.comp hv
  have ha := (ray hj.1).const_mul c.kStar⁻¹
  rw [mul_zero] at ha
  have ht := (strong b (center_core b h (Ioo_subset_Ico_self hj))).comp ha
  have hm : Tendsto (fun Z => turn b (angle Z) (center b (action Z) - center b j))
      (𝓝 (polar j 0)) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,turn,b.act_norm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hy
  have hs := hm.add ht
  rw [zero_add] at hs
  exact hs.congr (fun Z => by simp only [disk,map_sub,Function.comp_def,turn,sub_add_cancel])

end Tangential.PhaseGraph
