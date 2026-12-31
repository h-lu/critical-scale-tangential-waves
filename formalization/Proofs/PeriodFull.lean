module
public import Proofs.Small.Rising
public import Proofs.Spectral.Finish

/-! Strict period decrease on the full open stress interval.
The corrected small waves enter the first regular panel. The
remaining transfers use the exact valley path throughout. -/
public noncomputable section
namespace Tangential
open Set Galerkin Certificate.Chart
variable {c : Cells} {F : ℝ → Field} {P : Line}

lemma Small.entry (b : Frame c tau) (h : ValleyPath c F P) : Certificate.Entry b F P := by
  obtain ⟨t,ht,he⟩ := crossing b
  have hm := cross_seg ht
  have hp : 0 < t := by linarith only [ht.1]
  have hr := rising b h hm hp
  have hw : c.centerH F P (c.pathStress F (trough b t)) = field b t := by
    rw [Cells.centerH,h.inv_left (trough_mem b hm hp),trough_eq b hm]
    exact (h.center ((wave b hm hp).cycle b.lines)).1
  have hf := hr.value
  rw [he] at hr
  refine ⟨_,hr,(h.distance b hr.mem _ _ (by norm_num)).mpr ?_⟩
  rw [hw,hf]
  intro p _
  have hh := (BoundedContinuousFunction.dist_le (by norm_num : (0:ℝ) ≤ 1/10/4)).mp
    (joint b ht) (stretchPt (k b t) p)
  rw [Real.dist_eq] at hh
  exact hh

theorem ValleyPath.period_law (h : ValleyPath c F P) :
    ∀ H ∈ Ioo 0 c.HStar, deriv (c.lengthH F P) H < 0 := by
  obtain ⟨b⟩ := frame h.lines tau_pos
  exact Spectral.period_of_entry h (Small.entry b h)

end Tangential
