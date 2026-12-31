module
public import Proofs.Interface.Scale

/-! The common action interval is valid at every point of the
deformation, including the flat starting slope. -/
public noncomputable section
namespace Tangential.Geometry.Admissible
open Set Filter MeasureTheory
open scoped ContDiff Topology
variable {c : Cells} {g : Geometry} {I ρ : ℝ} {F : ℝ → Field} {P : Line}
variable (h : g.Admissible) (hc : ActionData c F P)
include h hc

lemma minimum {t : ℝ} (ht : ∀ y, g.κ t ≤ g.κ y) : g.Imax c = g.J c t := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt (range_nonempty _)
  · rintro _ ⟨y,rfl⟩
    exact mul_le_mul_of_nonneg_left (fourThirds_mono (h.pos t) (ht y)) hc.maximum_pos.le
  intro d hd
  exact ⟨_,mem_range_self t,hd⟩

lemma imax_pos : 0 < g.Imax c := by
  obtain ⟨t,ht⟩ := h.k_min
  rw [h.minimum hc ht]
  exact mul_pos hc.maximum_pos (fourThirds_pos (h.pos t))

lemma path_le (hr : ρ ∈ Icc (0:ℝ) 1) (y : ℝ) :
    g.Imax c ≤ c.jMax * fourThirds (g.slopePath ρ y) := by
  obtain ⟨t,ht⟩ := h.k_min
  rw [h.minimum hc ht]
  exact mul_le_mul_of_nonneg_left (fourThirds_mono (h.pos t) (h.slope_min ht hr y)) hc.maximum_pos.le

lemma imax_le (y : ℝ) : g.Imax c ≤ g.J c y := by
  simpa only [h.path_one,J] using h.path_le hc (right_mem_Icc.mpr zero_le_one) y

lemma path_action (hr : ρ ∈ Icc (0:ℝ) 1) (y : ℝ) (hi : I ∈ Ico 0 (g.Imax c)) :
    I / fourThirds (g.slopePath ρ y) ∈ Ico 0 c.jMax :=
  let hp := fourThirds_pos (h.slope_pos hr y)
  ⟨div_nonneg hi.1 hp.le,(div_lt_iff₀ hp).mpr (hi.2.trans_le (h.path_le hc hr y))⟩

lemma local_action (hi : I ∈ Ico 0 (g.Imax c)) (y : ℝ) : g.jy y I ∈ Ico 0 c.jMax := by
  simpa only [h.path_one,jy] using h.path_action hc (right_mem_Icc.mpr zero_le_one) y hi

lemma closed_action (hi : I ∈ Icc 0 (g.Imax c)) (y : ℝ) : g.jy y I ∈ Icc 0 c.jMax :=
  let hp := fourThirds_pos (h.pos y)
  ⟨div_nonneg hi.1 hp.le,(div_le_iff₀ hp).mpr (hi.2.trans (h.imax_le hc y))⟩

omit hc in
lemma continuous_j : Continuous (fun p : Pt => g.jy p.2 p.1) :=
  continuous_fst.div (h.fourThirds_cont.comp continuous_snd)
    (fun p => (fourThirds_pos (h.pos p.2)).ne')

lemma analytic_range (hi : I ∈ Ico 0 (g.Imax c)) :
    ∀ᶠ t in 𝓝 I, ∀ y ∈ Icc 0 g.ell, AnalyticAt ℝ c.k (g.jy y t) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y _
  exact (h.continuous_j.tendsto (I,y)).eventually
    ((isOpen_analyticAt ℝ c.k).mem_nhds (hc.k_analytic _ (h.local_action hc hi y)))

end Tangential.Geometry.Admissible
