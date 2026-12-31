module
public import Proofs.Frequency.Endpoint

/-! Period and stress parameterize the same physical family.
All statements here leave the frequency function free. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {P K : Line} {F : ℝ → Field} {H T : ℝ}

structure PeriodData (c : Cells) (F : ℝ → Field) (P : Line) extends ValleyPath c F P where
  planar : c.Planar
  length_eq : c.L = c.lengthH F P

lemma Cells.Planar.pulse (h : c.Planar) : c.PulseStatement := h.2.2.2.1
lemma Cells.Planar.waves (h : c.Planar) : c.WaveStatement := h.2.2.2.2.1
lemma Cells.Planar.wave (h : c.Planar) (ht : c.LStar < T) : Wave c.upper (c.W T) T :=
  (h.waves.1 _ ht).1

theorem period_data : ∃ c F P, PeriodData c F P := by
  obtain ⟨c,hc⟩ := planar_cells
  obtain ⟨F,P,h⟩ := hc.1.valley_path
  refine ⟨{ c with L := c.lengthH F P },F,P,⟨?_,hc,rfl⟩⟩
  have hv (u) (hu : u ∈ Ioo 0 c.lineValue) := h.solution u hu
  exact ⟨hc.1,fun u hu => ⟨⟨(hv u hu).cell,(hv u hu).least,(hv u hu).even⟩,
    (hv u hu).order⟩,h.coordinate⟩

namespace PeriodData
variable (h : PeriodData c F P)
include h

lemma bij : BijOn c.L (Ioo 0 c.HStar) (Ioi c.LStar) := by
  rw [h.length_eq]
  exact h.toValleyPath.period_bij

lemma analytic : AnalyticOnNhd ℝ c.L (Ioo 0 c.HStar) := by
  rw [h.length_eq]
  exact h.toValleyPath.length_analytic

lemma slope (hi : H ∈ Ioo 0 c.HStar) : deriv c.L H < 0 := by
  rw [h.length_eq]
  exact h.toValleyPath.period_law _ hi

lemma wh (hi : H ∈ Ioo 0 c.HStar) : c.WH H = c.centerH F P H := by
  rw [Cells.WH,h.length_eq]
  exact h.toValleyPath.wave_unique (h.planar.wave (h.toValleyPath.period_gt hi))
    (h.toValleyPath.waveH hi).1

lemma lengthStress_mem (ht : T ∈ Ioi c.LStar) : c.lengthStress T ∈ Ioo 0 c.HStar :=
  (h.toValleyPath.all_waves (h.planar.wave ht)).1

lemma right (ht : T ∈ Ioi c.LStar) : c.L (c.lengthStress T) = T := by
  rw [h.length_eq]
  exact (h.toValleyPath.all_waves (h.planar.wave ht)).2.2.symm

lemma left (hi : H ∈ Ioo 0 c.HStar) : c.lengthStress (c.L H) = H :=
  h.bij.injOn (h.lengthStress_mem (h.bij.mapsTo hi)) hi (h.right (h.bij.mapsTo hi))

lemma stress : c.StressFamily := by
  have hc := h.lines
  have hv := h.toValleyPath
  have hq := h.planar.pulse
  refine ⟨hc.hStar_pos,hc.hStar_value,hc.stress_constant,hc.pulse_stress,?_,?_,
    h.analytic,?_,h.length_eq.symm ▸ hv.length_zero,h.length_eq.symm ▸ hv.length_line,
    hc.above_star,hq.2.1,hc.long_approx hq,?_,?_⟩
  · intro H hH
    rw [h.wh hH,h.length_eq]
    exact ((hv.by_stress hq).2.2.2.2.1 H hH)
  · intro W L hw
    obtain ⟨hi,he,ht⟩ := hv.all_waves hw
    exact ⟨_,hi,he.trans (h.wh hi).symm,by rw [h.length_eq]; exact ht⟩
  · obtain ⟨e,ha,he⟩ := hv.analytic_angles
    refine ⟨e,ha,fun H hH => ?_⟩
    have hh : c.angleProfile c.WH H = angleChange (c.centerH F P H) (c.lengthH F P H) := by
      unfold Cells.angleProfile
      rw [h.wh hH,h.length_eq]
      rfl
    rw [hh]
    exact he H hH
  · exact (show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 c.HStar from Ioo_mem_nhdsGT hc.hStar_pos).mono
      fun _ hx => h.slope hx
  exact (show ∀ᶠ x in 𝓝[<] c.HStar, x ∈ Ioo 0 c.HStar from Ioo_mem_nhdsLT hc.hStar_pos).mono
    fun _ hx => h.slope hx

end PeriodData
end Tangential
