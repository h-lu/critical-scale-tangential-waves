module
public import Proofs.StressPath.Angles

/-! A bounded sequence of periods would keep the crest at bounded
distance from the vanishing minimum, contradicting the amplitude floor. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {W : Field} {T : ℝ}

lemma Wave.peak_lower (hw : Wave c.upper W T) (hc : c.Lines) : c.v₀ ≤ W (0,0) := by
  obtain ⟨s,hs⟩ := hw.centered hc.isUpper
  apply (hw.1.amplitude (m:=c.v₀) (fun s =>
    mul_le_mul_of_nonneg_left (hc.isUpper.minimum s) (by norm_num))).trans
  refine csSup_le (univ_nonempty.image _) ?_
  rintro _ ⟨p,_,rfl⟩
  change |W p| ≤ _
  rw [abs_of_pos (hw.1.2.2 p)]
  exact (hs p).trans (hw.1.max_normal hc.isUpper _ _)

lemma IsUpper.moving_z {V : Line} {G : ℕ → Field} {s z : ℝ} {a : ℕ → ℝ}
    (hV : IsUpper V) (hg : ∀ n, PositiveCell V (G n))
    (ht : Tendsto (fun n => G n (s,z)) atTop (𝓝 T)) (ha : Tendsto a atTop (𝓝 z)) :
    Tendsto (fun n => G n (s,a n)) atTop (𝓝 T) := by
  obtain ⟨B,_,hb⟩ := hV.tangent_bounds 1
  refine ht.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => B*|z-a n|) atTop (𝓝 0) by
      simpa only [sub_self,abs_zero,mul_zero] using ((tendsto_const_nhds (x:=z)).sub ha).abs.const_mul B)
    (fun _ => dist_nonneg) (fun n => ?_))
  rw [Real.dist_eq]
  exact line_dist_le (g:=fun z => G n (s,z)) (h:=fun z => dy (G n) (s,z))
    (fun z => slice_y ((hg n).1.1.differentiable (by decide)) (s,z))
    (fun z => hb _ (hg n) (s,z)) _ _

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma period_zero : Tendsto P (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  by_contra hn
  obtain ⟨a,ha,hh⟩ := frequently_iff_seq_forall.mp ((show ∃ᶠ u in 𝓝[>] (0:ℝ), ¬B ≤ P u by
      exact not_eventually.mp hn).and_eventually
        (show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 c.lineValue from Ioo_mem_nhdsGT h.lines.lineValue_pos))
  have hx (n : ℕ) : P (a n)/2 ∈ Icc 0 (B/2) :=
    ⟨(half_pos (h.solution _ (hh n).2).least.1).le,div_le_div_of_nonneg_right
      (lt_of_not_ge (hh n).1).le (by norm_num)⟩
  obtain ⟨z,_,φ,hφ,hz⟩ := isCompact_Icc.tendsto_subseq (x:=fun n => P (a n)/2) hx
  have he : Tendsto (fun n => F (a (φ n)) (0,z)) atTop (𝓝 0) :=
    (tendsto_pi_nhds.mp h.zero_limit.fst_nhds (0,z)).comp (ha.comp hφ.tendsto_atTop)
  have ht := h.lines.isUpper.moving_z (G:=fun n => F (a (φ n))) (fun n =>
    (h.solution _ (hh _).2).cell) he hz
  apply h.lines.v₀_pos.not_ge
  apply ge_of_tendsto' ht
  intro n
  simpa only [crestPath,shift,zero_add,Function.comp_apply] using
    (h.wave (hh (φ n)).2).peak_lower h.lines

lemma inv_zero : Tendsto (c.invStress F) (𝓝[>] 0) (𝓝[>] 0) := by
  have hi : ∀ᶠ H in 𝓝[>] (0:ℝ), H ∈ Ioo 0 c.HStar := Ioo_mem_nhdsGT h.lines.hStar_pos
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun a ha => hi.mono fun _ hu =>
    ha.trans (h.inv_mem hu).1,fun b hb => ?_⟩,hi.mono fun _ hu => (h.inv_mem hu).1⟩
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hb h.lines.lineValue_pos)
  have hm : v ∈ Ioo 0 c.lineValue := ⟨hv,(lt_min_iff.mp hv').2⟩
  filter_upwards [hi,Ioo_mem_nhdsGT (h.stress_pos hm)] with H hH hH'
  apply lt_trans _ (lt_min_iff.mp hv').1
  rw [← h.stress_mono.lt_iff_lt (h.inv_mem hH) hm,h.inv_right hH]
  exact hH'.2

lemma length_zero : Tendsto (c.lengthH F P) (𝓝[>] 0) atTop :=
  h.period_zero.comp h.inv_zero

end ValleyPath
end Tangential
