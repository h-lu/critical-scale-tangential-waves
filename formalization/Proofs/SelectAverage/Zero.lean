module
public import Proofs.SelectAverage.Average

/-! A last-zero estimate extends the derivative through an arbitrary closed zero set. -/
@[expose] public noncomputable section
namespace Tangential.SelectAverage
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

variable {f₀ l : Line}

lemma last_zero (hf : Continuous f₀) (hy : f₀ y = 0) (hz : f₀ a ≠ 0)
    (he : 0 < ε) (hd : ∀ t ∈ uIcc y a, f₀ t ≠ 0 → HasDerivAt f₀ (l t) t ∧ |l t| < ε) :
    |f₀ a| < ε * |a-y| := by
  let Z := uIcc y a ∩ {t | f₀ t = 0}
  have hc : IsCompact Z := isCompact_uIcc.inter_right (isClosed_eq hf continuous_const)
  have h₀ : y ∈ Z := ⟨left_mem_uIcc,hy⟩
  obtain ⟨z,⟨h₁,h₂⟩,hm⟩ := hc.exists_isMinOn (f:=fun z => |a-z|) ⟨y,h₀⟩
    (continuous_const.sub continuous_id).abs.continuousOn
  change f₀ z = 0 at h₂
  have hne : a ≠ z := fun h => hz (h.symm ▸ h₂)
  have hu := (uIcc_subset_uIcc h₁ (right_mem_uIcc (a:=y) (b:=a)))
  have ht (t : ℝ) (hi : t ∈ uIcc z a) (hh : |a-t| < |a-z|) :
      HasDerivAt f₀ (l t) t ∧ |l t| < ε :=
    hd t (hu hi) fun h => hh.not_ge (hm (show t ∈ Z from ⟨hu hi,h⟩))
  have hp : |a-z| ≤ |a-y| := hm h₀
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hp he.le)
  rw [← div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  rcases hne.lt_or_gt with h|h
  · have hl (t) (hi : t ∈ Ioo a z) : HasDerivAt f₀ (l t) t ∧ |l t| < ε :=
      ht t (by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self hi) (by
        rw [abs_of_neg (sub_neg.mpr hi.1),abs_of_neg (sub_neg.mpr h)]
        linarith only [hi.2])
    obtain ⟨t,hi,hh⟩ := exists_hasDerivAt_eq_slope f₀ l h hf.continuousOn
      (fun t ht => (hl t ht).1)
    have he := (hl t hi).2
    rw [hh,h₂,zero_sub,abs_div,abs_neg,abs_sub_comm] at he
    exact he
  have hl (t) (hi : t ∈ Ioo z a) : HasDerivAt f₀ (l t) t ∧ |l t| < ε :=
    ht t (by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hi) (by
      rw [abs_of_pos (sub_pos.mpr hi.2),abs_of_pos (sub_pos.mpr h)]
      linarith only [hi.1])
  obtain ⟨t,hi,hh⟩ := exists_hasDerivAt_eq_slope f₀ l h hf.continuousOn
    (fun t ht => (hl t ht).1)
  have he := (hl t hi).2
  rwa [hh,h₂,sub_zero,abs_div] at he

lemma at_zero (hf : Continuous f₀) (hl : ContinuousAt l y) (hy : f₀ y = 0) (hz : l y = 0)
    (hd : ∀ᶠ z in 𝓝 y, f₀ z ≠ 0 → HasDerivAt f₀ (l z) z) : HasDerivAt f₀ 0 y := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : ∀ᶠ z in 𝓝 y, |l z| < ε :=
    hl.abs.eventually (gt_mem_nhds (by simpa [hz] using hε))
  obtain ⟨r,hr,hk⟩ := Metric.mem_nhds_iff.mp (hd.and he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hr)]
    with a ha h'
  rw [slope_def_field,dist_zero_right,Real.norm_eq_abs,hy,sub_zero,abs_div]
  by_cases ha₀ : f₀ a = 0
  · simpa [ha₀] using hε
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (show a ≠ y from ha)))]
  have hh := (convex_ball y r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) h'
  exact last_zero hf hy ha₀ hε (fun t ht hn => ⟨(hk (hh ht)).1 hn,(hk (hh ht)).2⟩)

end Tangential.SelectAverage
