module
public import Proofs.Frequency.Action

/-! Inversion at regular values, with the same inverse functions
as the physical stress and action parameters. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {H j T : ℝ}

lemma inverse_analytic {f g : Line} {x y m : ℝ} {S : Set ℝ} (hs : S ∈ 𝓝 x)
    (ha : AnalyticAt ℝ f x) (hd : HasDerivAt f m x)
    (hm : m ≠ 0) (he : f x = y) (hl : LeftInvOn g f S) :
    AnalyticAt ℝ g y ∧ HasDerivAt g m⁻¹ y := by
  obtain ⟨G,hG,hv,hD,hr,_⟩ := analytic_line_inverse ha hd he hm
  have hh : G =ᶠ[𝓝 y] g := by
    have ht := hG.continuousAt.tendsto
    rw [hv] at ht
    filter_upwards [hr,ht.eventually hs] with z hz hs'
    exact (hl hs').symm.trans (congrArg g hz)
  exact ⟨hG.congr hh,hD.congr_of_eventuallyEq hh.symm⟩

def Cells.actionStress (c : Cells) := Function.invFunOn c.j (Icc 0 c.HStar)

namespace PeriodData
variable (h : PeriodData c F P)
include h

lemma length_inverse (ht : T ∈ Ioi c.LStar) :
    AnalyticAt ℝ c.lengthStress T ∧
      HasDerivAt c.lengthStress (deriv c.L (c.lengthStress T))⁻¹ T := by
  have hi := h.lengthStress_mem ht
  have ha := h.analytic _ hi
  exact inverse_analytic (isOpen_Ioo.mem_nhds hi) ha ha.differentiableAt.hasDerivAt
    (h.slope hi).ne (h.right ht) (fun _ hx => h.left hx)

lemma j_left (hh : H ∈ Icc 0 c.HStar) : c.actionStress (c.j H) = H :=
  h.j_bij.invOn_invFunOn.1 hh

lemma j_right (hj : j ∈ Icc 0 c.jMax) : c.j (c.actionStress j) = j :=
  h.j_bij.invOn_invFunOn.2 hj

lemma j_mem (hj : j ∈ Ioo 0 c.jMax) : c.actionStress j ∈ Ioo 0 c.HStar := by
  obtain ⟨s,hs,rfl⟩ := h.j_interior.surjOn hj
  rwa [h.j_left (Ioo_subset_Icc_self hs)]

lemma j_inverse (hj : j ∈ Ioo 0 c.jMax) :
    AnalyticAt ℝ c.actionStress j ∧
      HasDerivAt c.actionStress (-tau/c.L (c.actionStress j)) j := by
  have hi := h.j_mem hj
  obtain ⟨ha,hd⟩ := h.j_local hi
  have hn := div_neg_of_neg_of_pos (neg_neg_of_pos (h.lines.LStar_pos.trans (h.bij.mapsTo hi))) tau_pos
  have he := inverse_analytic (isOpen_Ioo.mem_nhds hi) ha hd hn.ne
    (h.j_right (Ioo_subset_Icc_self hj)) (g:=c.actionStress) (fun _ h' => h.j_left (Ioo_subset_Icc_self h'))
  simpa only [neg_div,inv_neg,inv_div] using he

lemma j_max_limit : Tendsto c.actionStress (𝓝[<] c.jMax) (𝓝[>] 0) := by
  have hi : ∀ᶠ y in 𝓝[<] c.jMax, y ∈ Ioo 0 c.jMax := Ioo_mem_nhdsLT h.maximum_pos
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun a ha => hi.mono
    (fun _ hj => ha.trans (h.j_mem hj).1),fun b hb => ?_⟩,hi.mono fun _ hj => (h.j_mem hj).1⟩
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hb h.lines.hStar_pos)
  have hh : x ∈ Ioo 0 c.HStar := ⟨hx,(lt_min_iff.mp hx').2⟩
  filter_upwards [hi,Ioo_mem_nhdsLT (h.j_interior.mapsTo hh).2] with y hy hy'
  apply lt_of_lt_of_le _ (lt_min_iff.mp hx').1.le
  by_contra! hn
  have he := h.j_anti.antitoneOn (Ioo_subset_Icc_self hh)
    (Ioo_subset_Icc_self (h.j_mem hy)) hn
  rw [h.j_right (Ioo_subset_Icc_self hy)] at he
  exact hy'.1.not_ge he

end PeriodData
end Tangential
