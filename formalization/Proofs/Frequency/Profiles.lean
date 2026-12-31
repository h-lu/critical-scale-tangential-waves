module
public import Proofs.Frequency.Root

/-! Analyticity of all seven graph coordinates in signed square
root of action. The negative part is used only for the analytic
extension at the origin. -/
public noncomputable section
namespace Tangential.ActionData
open Set Filter Galerkin
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {j : ℝ}
variable (h : ActionData c F P)
include h

lemma physical_angle (hj : j ∈ Ioo 0 c.jMax) :
    c.F j = cycleAngle F P (c.invStress F (c.actionStress j)) := by
  have hi := h.j_mem hj
  rw [angular hj,h.interior _ hj,div_div_cancel₀ tau_pos.ne',inv_div]
  change stretch (c.L (c.actionStress j)/tau) (c.WH (c.actionStress j)) = _
  rw [h.wh hi,h.length_eq]
  rfl

lemma profile_analytic (d : Frame c tau) (hj : j ∈ Ioo 0 c.jMax) :
    AnalyticAt ℝ (fun t => d.source (c.F t)) j := by
  have hv := h.toPeriodData.toValleyPath
  have hi := h.j_mem hj
  have ha := ((hv.angle_analytic (hv.inv_mem hi) d).comp (hv.inv_analytic hi).1).comp (h.j_inverse hj).1
  apply ha.congr
  filter_upwards [isOpen_Ioo.mem_nhds hj] with x hx
  simp only [Function.comp_apply,h.physical_angle hx]

lemma local_profile (d : Frame c tau) :
    ∃ p : ℝ → Field, AnalyticAt ℝ (fun a => d.source (p a)) 0 ∧
      ∀ᶠ a in 𝓝[≥] (0:ℝ), p a = c.F (a^2) := by
  obtain ⟨b⟩ := frame h.lines h.lines.LStar_pos
  obtain ⟨g,hg⟩ := b.branch_exists
  obtain ⟨p,q,hp,hq,h0,h1⟩ := h.lines.cubic_bound
  obtain ⟨f,hf⟩ := hg.law hp hq (h0.trans_le h1)
  obtain ⟨β,hb⟩ := hf.parameter
  have hk := h.localLaw
  have ht : AnalyticAt ℝ β (c.k 0) := by rw [hk.value]; exact hb.analytic
  have hd := hb.slope
  rw [← hk.value] at hd
  have hv : β (c.k 0) = 0 := by rw [hk.value,hb.zero]
  have hs := mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos zero_lt_two h.lines.kStar_pos)) hf.pos) hk.slope
  rw [← hk.value] at hs
  obtain ⟨r,hr,hr0,he⟩ := signed_sqrt (ht.comp hk.analytic)
    hv (hd.comp 0 hk.analytic.differentiableAt.hasDerivAt) hs
  have htr : Tendsto r (𝓝 0) (𝓝 0) := by
    have hh := hr.continuousAt.tendsto
    rwa [hr0] at hh
  have ht2 : Tendsto (fun a : ℝ => a^2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.pow 2 : Tendsto (fun a : ℝ => a^2) (𝓝 0) (𝓝 ((0:ℝ)^2)))
  have hk2 : Tendsto (fun a : ℝ => c.k (a^2)) (𝓝 0) (𝓝 c.kStar) := by
    rw [← hk.value]
    exact hk.analytic.continuousAt.tendsto.comp ht2
  have hc : ∀ᶠ a in 𝓝 (0:ℝ), Core tau (b.profile g (r a)) := by
    filter_upwards [he,htr.eventually (hg.profile_solves hf),hk2.eventually hb.eqn,
      hk2.eventually (lt_mem_nhds h.lines.kStar_pos)] with a ha hsol hh hpos
    exact (hsol _ hpos (by rw [ha.1]; exact hh)).1.core h.lines hpos
  refine ⟨fun a => b.profile g (r a),?_,?_⟩
  · have ha : AnalyticAt ℝ (b.signedPoint g) (r 0) := by rw [hr0]; exact hg.point_analytic
    have hm := ((b.periodMap d (Cells.Lines.critical_rescale c)).analyticAt _).comp (ha.comp hr)
    apply hm.congr
    filter_upwards [hc] with a hh
    have hB := (b.angles_core _).mp hh
    rw [d.source_of_core hh]
    simp only [Function.comp_apply]
    conv_lhs => rw [← b.represented hB,b.periodMap_input d (inv_pos.mpr h.lines.kStar_pos)]
    rfl
  rw [← insert_Ioi,nhdsWithin_insert,eventually_sup]
  constructor
  · rw [eventually_pure]
    simp [hr0,b.profile_zero,Cells.F]
  have ht' : Tendsto (fun a : ℝ => a^2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht2.mono_left nhdsWithin_le_nhds,
      (eventually_mem_nhdsWithin).mono fun _ hh => pow_pos hh _⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin,
    ht'.eventually (show ∀ᶠ j in 𝓝[>] (0:ℝ), j ∈ Ioo 0 c.jMax from Ioo_mem_nhdsGT h.maximum_pos),
    (hk.limit.comp ht').eventually (hg.physical_family hf h.lines.rank_bounds hb)] with a ha ha' hj hw
  have hw' := (h.planar.waves.2.1 _ _ hw.1).2
  simp only [Function.comp_apply] at hw'
  rw [ha.2 (le_of_lt ha'),angular hj,← hw',stretch_inv (h.k_pos hj)]
  rfl

end Tangential.ActionData
