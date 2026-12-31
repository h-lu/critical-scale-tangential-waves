module
public import Proofs.Sections.Boundary

/-! The two boundary ratios, prior to the common change of scale. -/
public noncomputable section
namespace Tangential.Sections
open Set Filter
open scoped Topology ContDiff
variable {V : Line} {W u : Field} {s t : ℝ} {S : Set ℝ}

lemma v_first (W : Field) (s : ℝ) : dy (-dy W) (s,0) = crestK W s := by
  rw [dy_neg]; rfl

lemma v_zero (h : WaveOrPulse V W) (hV : IsUpper V) (s : ℝ) : (-dy W) (s,0) = 0 := by
  rw [Pi.neg_apply,(h.even hV).dy_zero (h.positive.axial hV).diff s,neg_zero]

lemma v_second (h : WaveOrPulse V W) (hV : IsUpper V) (s : ℝ) :
    dy (dy (-dy W)) (s,0) = 0 := by
  have he := congrFun (Radial.lap_velocity h.positive hV) (s,0)
  have h0 : dx (dx (-dy W)) (s,0) = 0 := by
    simp [dx,v_zero h hV]
  simpa only [lap,Pi.add_apply,h0,zero_add,Pi.smul_apply,Pi.mul_apply,v_zero h hV,
    zero_mul,smul_zero] using he

lemma v_third (h : WaveOrPulse V W) (hV : IsUpper V) (s : ℝ) :
    dy (dy (dy (-dy W))) (s,0) = Af ((2:ℝ) • V) (crest W) (crestK W) s := by
  have ha := h.positive.axial hV
  have he := congrFun (lap_dy ha.dy.neg.smooth) (s,0)
  rw [Radial.lap_velocity h.positive hV,dy_smul,dy_mul ha.dy.neg.diff (hV.axial.sub ha).diff,
    lap,Pi.add_apply] at he
  have hk : dx (dx (dy (-dy W))) (s,0) = deriv (deriv (crestK W)) s := by
    simp only [dx,v_first]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,v_first,
    v_zero h hV,hk,zero_mul,add_zero,liftLine] at he
  rw [Af,Pi.smul_apply,smul_eq_mul,crest]
  linarith only [he]

lemma OrderedProduct.origin (h : OrderedProduct S u) (hu : Axial u) (hS : Ray S)
    (hs : 0 ≤ s) (ht : s < t) :
    arbitrarily (combo s t (u (s,0)) (u (t,0)) u) := by
  apply arbitrarily.of_eventually
  filter_upwards [hS.near,self_mem_nhdsWithin] with w hw hw'
  have hc (a : ℝ) : Continuous (fun z => u (a,z)) :=
    hu.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hh : u (s,w)*u (t,0) ≤ u (s,0)*u (t,w) :=
    le_of_tendsto_of_tendsto
      (((hc t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul _)
      (((hc s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const _)
      (h.near hu hS hs ht hw hw')
  rw [combo,mul_comm (u (t,0))]
  exact sub_nonneg.mpr hh

lemma OrderedProduct.derivative (h : OrderedProduct S u) (hu : Axial u) (hS : Ray S)
    (h0 : ∀ s, u (s,0) = 0) (hs : 0 ≤ s) (ht : s < t) :
    arbitrarily (combo s t (dy u (s,0)) (dy u (t,0)) u) := by
  apply arbitrarily.of_eventually
  filter_upwards [hS.near,self_mem_nhdsWithin] with w hw hw'
  have he := right_deriv_nonneg
    (((slice_y hu.diff (s,0)).mul_const (u (t,w))).fun_sub
      ((slice_y hu.diff (t,0)).const_mul (u (s,w))))
    (by simp [h0]) ((h.near hu hS hs ht hw hw').mono fun _ hx => sub_nonneg.mpr hx)
  rw [combo,mul_comm (dy u (t,0))]
  exact he

lemma first_ratio (h : WaveOrPulse V W) (hV : IsUpper V) :
    AntitoneOn (f := crestK W / crest W) (Ici 0) := by
  obtain ⟨S,hS⟩ := h.strip hV
  have ha := h.positive.axial hV
  have ho : OrderedProduct S W := determinant h hV hS
  intro s hs t _ hst
  rcases hst.eq_or_lt with rfl|ht
  · exact le_rfl
  have hd := ho.origin ha hS.span hs ht
  have hh := combo_second ha hd (by simp [combo,mul_comm])
    (by simp [combo,(h.even hV).dy_zero ha.diff])
  rw [Pi.div_apply,Pi.div_apply,crest,crest,div_le_div_iff₀ (h.positive.2.2 (t,0)) (h.positive.2.2 (s,0))]
  unfold combo at hh
  unfold crestK
  linarith only [hh]

lemma second_ratio (h : WaveOrPulse V W) (hV : IsUpper V) :
    AntitoneOn (fun s => -Af ((2:ℝ) • V) (crest W) (crestK W) s / crestK W s) (Ici 0) := by
  obtain ⟨S,hS⟩ := h.strip hV
  have ha := (h.positive.axial hV).dy.neg
  have ho : OrderedProduct S (-dy W) := determinant_deriv h hV hS
  intro s hs t _ hst
  rcases hst.eq_or_lt with rfl|ht
  · exact le_rfl
  have hd := ho.derivative ha hS.span (v_zero h hV) hs ht
  have hh := combo_third ha hd (by simp [combo,v_zero h hV]) (by simp [combo,mul_comm])
    (by simp [combo,v_second h hV])
  rw [div_le_div_iff₀ (h.crest_pos hV t) (h.crest_pos hV s)]
  simp only [combo,v_third h hV,v_first] at hh
  linarith only [hh]

end Tangential.Sections

