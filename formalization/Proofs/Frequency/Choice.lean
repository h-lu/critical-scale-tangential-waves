module
public import Proofs.Frequency.Inverse

/-! The analytic inverse of the local flux fixes the extension
of the frequency to negative actions near the line. This makes the
two-sided derivative in the statement well-defined at zero. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P K : Line} {H j : ℝ}

def Cells.chooseFrequency (c : Cells) (K : Line) (j : ℝ) :=
  if j ≤ 0 then K j else if j < c.jMax then tau / c.L (c.actionStress j) else 0

structure ActionData (c : Cells) (F : ℝ → Field) (P : Line) extends PeriodData c F P where
  localLaw : SmallAction c c.k
  end_value : c.k c.jMax = 0
  interior : ∀ j ∈ Ioo 0 c.jMax, c.k j = tau / c.L (c.actionStress j)

namespace PeriodData
variable (h : PeriodData c F P)
include h

lemma frequency_germ (hk : SmallAction c K) : c.chooseFrequency K =ᶠ[𝓝 0] K := by
  have hh : c.chooseFrequency K =ᶠ[𝓝[>] 0] K := by
    filter_upwards [hk.waves,Ioo_mem_nhdsGT h.maximum_pos] with j hj hi
    obtain ⟨hp,W,hw,he⟩ := hj
    have hW := h.planar.waves.2.1 W _ hw
    have h1 := h.lengthStress_mem hW.1
    have h2 := Cells.j_flux h1
    rw [h.right hW.1,Cells.flux,← hW.2,he] at h2
    have h3 := h.j_left (Ioo_subset_Icc_self h1)
    rw [h2] at h3
    rw [Cells.chooseFrequency,ite_eq_right hi.1.not_ge,ite_eq_left hi.2,h3,h.right hW.1,
      div_div_cancel₀ tau_pos.ne']
  obtain ⟨S,hS,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hh
  filter_upwards [hS] with x hx
  rcases le_or_gt x 0 with he|he
  · exact ite_eq_left he
  exact hs ⟨hx,he⟩

lemma choose (hk : SmallAction c K) :
    ActionData { c with k := c.chooseFrequency K } F P := by
  have he := h.frequency_germ hk
  have hd := he.deriv_eq
  refine ⟨⟨⟨h.lines,fun u hu => ?_,h.coordinate⟩,h.planar,h.length_eq⟩,
    ⟨hk.analytic.congr he.symm,he.self_of_nhds.trans hk.value,hd.trans_lt hk.slope,?_⟩,
    by change c.chooseFrequency K c.jMax = 0
       simp [Cells.chooseFrequency,h.maximum_pos.not_ge],fun j hj => ?_⟩
  · have hw := h.solution u hu
    exact ⟨⟨hw.cell,hw.least,hw.even⟩,hw.order⟩
  · change ∀ᶠ j in 𝓝[>] (0:ℝ), 0 < c.chooseFrequency K j ∧
      ∃ W, Wave c.upper W (tau / c.chooseFrequency K j) ∧
        sqMass (slab (tau / c.chooseFrequency K j)) (dy W) / tau = j
    filter_upwards [hk.waves,he.filter_mono nhdsWithin_le_nhds] with j hj he'
    rwa [he']
  change j ∈ Ioo 0 c.jMax at hj
  change c.chooseFrequency K j = tau / c.L (c.actionStress j)
  rw [Cells.chooseFrequency,ite_eq_right hj.1.not_ge,ite_eq_left hj.2]

end PeriodData

theorem action_data : ∃ c F P, ActionData c F P := by
  obtain ⟨c,F,P,h⟩ := period_data
  obtain ⟨_,hk⟩ := h.lines.small_action
  exact ⟨_,F,P,h.choose hk⟩

end Tangential
