module
public import Proofs.CylVary.Branch

/-! Joint continuity along positive-scale paths and through the edge of the extended background. -/
@[expose] public noncomputable section
namespace Tangential.CylVary
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear CylTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C B L D e m : ℝ} {η : ℝ → ℝ} {u v M V : Field} {S : Set Pt} {X : ℝ → Pt}


open Wall

lemma positive (d : Built g c A I₀) :
    ∃ a > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Positive g A h a := by
  obtain ⟨a,C,ha,_,hb⟩ := d.upper.1
  refine ⟨a,ha,?_⟩
  filter_upwards [small_iff.mp hb] with h hs
  exact ⟨d.geo,hs.1,ha,fun x hx =>
    (le_mul_of_one_le_right ha.le (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hs.1.1.le))).trans
      (hs.2.2.2.2.1 x hx).1⟩

section
variable {E : Type*} [TopologicalSpace E] {H : E → ℝ} {Y : E → Pt}
    {U : Set E} {p : E} {r z : E → ℝ}

lemma branch_cont (hp : p ∈ U) (hh : ContinuousWithinAt H U p) (hy : ContinuousWithinAt Y U p)
    (hs : ∀ x ∈ U, Positive g A (H x) a) (hm : Y p ∈ g.Ω) :
    ContinuousWithinAt (fun x => A (H x) (Y x)) U p := by
  have hx := hs p hp
  obtain ⟨C,hC,hb⟩ := lap_bound hx
  have ht := hy.eventually (hx.geo.isOpen.mem_nhds hm)
  have hf : ContinuousAt (A (H p)) (Y p) :=
    hx.sol.2.1.2.continuousOn.continuousAt (hx.geo.isOpen.mem_nhds hm)
  have h₁ := (hf.comp_continuousWithinAt hy).tendsto
  have hz : Tendsto (fun x => A (H x) (Y x) - A (H p) (Y x)) (𝓝[U] p) (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun x => |H x^3-H p^3| * C/(a*H p)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,ht] with x h hu
      rw [Real.norm_eq_abs]
      exact branch_bound hx (hs _ h) hC hb _ (subset_closure hu)
    have h₀ := (((hh.tendsto.pow 3).sub_const (H p ^ (3:ℕ))).abs.mul_const C).div_const (a*H p)
    rw [sub_self,abs_zero,zero_mul,zero_div] at h₀
    exact h₀
  simpa only [ContinuousWithinAt,Function.comp_apply,sub_add_cancel,zero_add] using hz.add h₁

lemma bh_cont (hp : p ∈ U) (hh : ContinuousWithinAt H U p) (hy : ContinuousWithinAt Y U p)
    (hs : ∀ x ∈ U, Positive g A (H x) a) (hm : Y p ∈ g.Ω) :
    ContinuousWithinAt (fun x => g.Bh A (H x) (Y x)) U p := by
  have hx := hs p hp
  have hf : ContinuousAt g.p (Y p) :=
    hx.geo.smooth_p.continuousOn.continuousAt
      (mem_of_superset (hx.geo.isOpen.mem_nhds hm) subset_closure)
  exact ((branch_cont hp hh hy hs hm).sub (hf.comp_continuousWithinAt hy)).div hh hx.hp.ne'

lemma support_tube (d : Built g c A I₀) (hv : d.Valid h)
    (hz : √h*s ∈ tsupport d.ξ) (y : ℝ) : g.tube y (h*s) ∈ g.Ω := by
  obtain ⟨_,R,hr,ht,_⟩ := d.geo.tubular
  apply (ht y _ _).1
  have he : |√h*s| < 2 := abs_lt.mpr (d.outer.2.2 hz)
  have hd := mul_lt_mul_of_pos_left he (Real.sqrt_pos.mpr hv.1)
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),← mul_assoc,Real.mul_self_sqrt hv.1.le,
    mul_comm _ (2:ℝ)] at hd
  rw [abs_mul,abs_of_pos hv.1]
  exact hd.trans (hv.2.2.1.trans hr)

lemma correction_cont (d : Built g c A I₀) (hp : p ∈ U)
    (hh : ContinuousWithinAt H U p) (hy : ContinuousWithinAt r U p)
    (hz : ContinuousWithinAt z U p)
    (hs : ∀ x ∈ U, Positive g A (H x) a) (hv : d.Valid (H p)) :
    ContinuousWithinAt (fun x => d.ξ (√(H x)*z x) *
      g.Bh A (H x) (g.tube (r x) (H x*z x))) U p := by
  have hu := hh.sqrt.mul hz
  by_cases hi : √(H p)*z p ∈ tsupport d.ξ
  · have hm := support_tube d hv hi (r p)
    have he := d.geo.frame.tube_smooth.continuous.continuousAt.comp_continuousWithinAt
      (hy.prodMk (hh.mul hz))
    exact (d.outer.1.continuous.continuousAt.comp_continuousWithinAt hu).mul (bh_cont hp hh he hs hm)
  apply (continuousWithinAt_const (b:=(0:ℝ))).congr_of_eventuallyEq
  · filter_upwards [hu.eventually (isClosed_tsupport d.ξ |>.isOpen_compl |>.mem_nhds hi)]
      with x hx
    change √(H x)*z x ∉ tsupport d.ξ at hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport hi,zero_mul]

end

end Tangential.CylVary
