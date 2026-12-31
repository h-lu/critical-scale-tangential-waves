module
public import Proofs.Cubic.Tests

/-! Comparison on the first and last nodal intervals.  The comparison
solution has at most one zero on the right half-line. -/
public noncomputable section
namespace Tangential.Cells.Lines
open Filter Set
open scoped Topology
variable {c : Cells} {f g : Line} {a k : ℝ} (hc : c.Lines)

lemma test_wr (hf : LineMode c.lower a f) (hg : TestLevel c k g) (t : ℝ) :
    HasDerivAt (wr f g) ((2*(c.lower t-c.well t)+(k-a))*f t*g t) t := by
  convert wr_deriv (hf.du t).differentiableAt (hg.du t).differentiableAt
    (hf.dd t) (hg.dd t) using 1
  ring

include hc

lemma ground_comparison : c.a ≤ 5*c.rateB^2 := by
  by_contra! hn
  refine rise_impossible (test_wr hc.lower_mode.1 hc.ground_test)
    (by simp [wr,hc.phi_center,hc.ground_test.center]) (fun t ht => ?_)
    (wr_lim (hc.lower_mode.1.limits hc.lower_confines) hc.ground_test.vanish)
  exact mul_pos (mul_pos (by linarith only [hc.lower_well ht.le,hn]) (hc.phi_pos t))
    (pow_pos (c.sechB_pos t) _)

lemma last_node (hf : LineMode c.lower a f) (ha : a < 3*c.rateB^2)
    {s : ℝ} (hs : 0 ≤ s) (he : f s = 0) (hp : ∀ t, s < t → 0 < f t) :
    c.testNode s < 0 := by
  by_contra! hh
  have hd := test_wr hf hc.node_test
  have hm : StrictAntiOn (-(wr f c.testNode)) (Ici s) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun t _ => (hd t).neg.continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro t ht
    rw [(hd t).neg.deriv]
    exact neg_neg_of_pos (mul_pos (mul_pos
      (by linarith only [ha,hc.lower_well (hs.trans (mem_Ioi.mp ht).le)]) (hp t ht))
        (hc.node_sign hs ht hh))
  have hl := wr_lim (hf.limits hc.lower_confines) hc.node_test.vanish
  have hw := strictAnti_tendsto_pos hm (by simpa using! hl.neg) s le_rfl
  have hn : 0 ≤ deriv f s := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := ((deriv_neg_right (hf.du s) h).and
      (eventually_mem_nhdsWithin (a := s) (s := Ioi s))).exists
    exact (hp x hx').not_ge (hx.le.trans he.le)
  simp only [Pi.neg_apply,wr,he,zero_mul,sub_zero,neg_pos] at hw
  exact hw.not_ge (mul_nonneg hn hh)

lemma first_node (hf : LineMode c.lower a f) (ha : a < 3*c.rateB^2)
    {s : ℝ} (hs : 0 < s) (he : f s = 0) (hp : ∀ t ∈ Ico 0 s, 0 < f t) :
    0 < c.testNode s := by
  by_contra! hh
  have hd := test_wr hf hc.node_test
  have hm : StrictAntiOn (wr f c.testNode) (Icc 0 s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hd t).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith only [ha,hc.lower_well ht.1.le])
      (hp t ⟨ht.1.le,ht.2⟩)) (lt_of_not_ge fun h => hh.not_gt (hc.node_sign ht.1.le ht.2 h))
  have hw := hm (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  have hn : deriv f s ≤ 0 := by
    by_contra! h
    have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp (hf.du s)).1
    obtain ⟨t,ht,ht',ht''⟩ := ((hl.eventually (lt_mem_nhds h)).and
      ((eventually_mem_nhdsWithin (a:=s) (s:=Iio s)).and
        (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hs)))).exists
    change 0 < slope f s t at ht
    rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr ht'),zero_mul,he,sub_zero] at ht
    exact (hp t ⟨ht''.le,ht'⟩).not_ge ht.le
  have hc' := hf.center hc.lower_confines (hp 0 ⟨le_rfl,hs⟩).ne'
  simp only [wr,he,hc',hc.node_test.center,zero_mul,mul_zero,sub_zero] at hw
  exact hw.not_ge (mul_nonneg_of_nonpos_of_nonpos hn hh)

lemma even_comparison_pos (hf : LineMode c.lower a f) (ha : -c.a ≠ a) (h0 : 0 < f 0) :
    3*c.rateB^2 ≤ a := by
  by_contra! hl
  obtain ⟨x,hx⟩ := hc.lower_mode.1.different_has_zero hf hc.lower_confines ha hc.phi_pos
  obtain ⟨s,hs,he,hn⟩ := hf.last_zero hc.lower_confines hx
  have hneg : c.testNode s < 0 := by
    have ht : s < s+1 := by linarith
    rcases (hn _ ht).lt_or_gt with h|h
    · exact hc.last_node hf.neg hl hs (by simp [he]) (sign_constant hf.1.continuous.neg
        ordConnected_Ioi (fun t ht => neg_ne_zero.mpr (hn t ht))
        (mem_Ioi.mpr ht) (neg_pos.mpr h))
    exact hc.last_node hf hl hs he (sign_constant hf.1.continuous ordConnected_Ioi
      hn (mem_Ioi.mpr ht) h)
  let S := Ici (0:ℝ) ∩ {t | f t = 0}
  have hb : BddBelow S := ⟨0,fun _ h => h.1⟩
  have hm : sInf S ∈ S := (isClosed_Ici.inter (isClosed_eq hf.1.continuous continuous_const)).csInf_mem
    ⟨s,hs,he⟩ hb
  have ht : 0 < sInf S := lt_of_le_of_ne hm.1 (fun h => h0.ne' (h ▸ hm.2))
  have hp := sign_constant hf.1.continuous (ordConnected_Ico (a:=0) (b:=sInf S))
    (fun t h hz => h.2.not_ge (csInf_le hb ⟨h.1,hz⟩)) (left_mem_Ico.mpr ht) h0
  have hu := hc.first_node hf hl ht hm.2 hp
  rcases (csInf_le hb (show s ∈ S from ⟨hs,he⟩)).eq_or_lt with h|h
  · exact hneg.not_ge (h ▸ hu.le)
  exact hneg.not_ge (hc.node_sign ht.le h hu.le).le

theorem even_comparison (hf : LineMode c.lower a f) (ha : -c.a ≠ a) (h0 : f 0 ≠ 0) :
    3*c.a/5 ≤ a := by
  have he : 3*c.rateB^2 ≤ a := h0.lt_or_gt.elim
    (fun h => hc.even_comparison_pos hf.neg ha (neg_pos.mpr h))
    (hc.even_comparison_pos hf ha)
  linarith only [he,hc.ground_comparison]

end Tangential.Cells.Lines
