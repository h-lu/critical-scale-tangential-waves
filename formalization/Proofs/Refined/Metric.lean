module
public import Proofs.Refined.Choice

/-! A mark at the midpoint of an increasing primitive reaches every angle within half the total cost. -/
@[expose] public noncomputable section
namespace Tangential.Refined
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis GrowthWeight GrowthGap LiftGap GrowthRate

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {σ τ H ξ T : Line} {σₙ : ℕ → Line}
  {B ε K L a d t y h : ℝ} {Y S : Steps} {U : Solutions}

open ModePeak ForcedPeak
variable (hc : c.Planar) (hg : g.Admissible) (hl : g.StressLimits c A S U H)

lemma cutoff : ∃ ξ, GaussianCutoff ξ := by
  refine ⟨fun x => (patch 1 x)^2,(patch_reg 1).pow 2,fun x => sq_nonneg _,?_,?_⟩
  · intro x hx
    by_contra hy
    have he := patch_zero one_pos (x:=x) (fun h => hy
      ⟨by linarith only [h.1],by linarith only [h.2]⟩)
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [he] with z hz
    simp [hz]
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1:ℝ)/4 < 0) (by norm_num : (0:ℝ) < 1/4)]
    with x hx
  rw [SectionCut.patch_full one_pos (abs_le.mpr ⟨by linarith [hx.1],hx.2.le⟩),one_pow]

include hg in
lemma midpoint (ht : Scale T L) :
    ∃ m ∈ Icc 0 g.ell, Reach g T m ((T g.ell - T 0)/2) := by
  have he := ht.mono hg.length.le
  obtain ⟨m,hm,hv⟩ := intermediate_value_Icc hg.length.le ht.cont.continuousOn
    (show (T 0+T g.ell)/2 ∈ Icc (T 0) (T g.ell) from ⟨by linarith,by linarith⟩)
  refine ⟨m,hm,fun y => ?_⟩
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico hg.length y 0
  rw [zero_add,zsmul_eq_mul] at hi
  refine ⟨y-i*g.ell,⟨i,by rw [sub_sub_cancel]⟩,?_⟩
  rw [cost,hv,abs_le]
  exact ⟨by linarith only [ht.mono hi.1],by linarith only [ht.mono hi.2.le]⟩

end Tangential.Refined
