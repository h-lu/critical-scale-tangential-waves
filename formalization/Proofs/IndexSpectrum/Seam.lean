module
public import Proofs.IndexSpectrum.Upper

/-! Periodizing an interior test keeps the seam smooth. The map is linear before taking any derivatives. -/
@[expose] public noncomputable section
namespace Tangential.IndexSpectrum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube IndexTube

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {i j m : ℕ} {C B T R l : ℝ} {L : Steps} {U : Solutions} {H : Line}

def wrap (ht : 0 < T) : Field →ₗ[ℝ] Field where
  toFun f x := f (x.1,toIcoMod ht 0 x.2)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma wrap_per (ht : 0 < T) (f : Field) : Period (wrap ht f) T := by
  funext x
  change f (x.1,toIcoMod ht 0 (x.2+T)) = _
  rw [toIcoMod_periodic ht 0 x.2]; rfl

lemma wrap_value (ht : 0 < T) (f : Field) (hx : x.2 ∈ Ico 0 T) : wrap ht f x = f x := by
  have he : toIcoMod ht 0 x.2 = x.2 := (toIcoMod_eq_iff ht).mpr
    ⟨by simpa using hx, 0,by simp⟩
  change f (x.1,toIcoMod ht 0 x.2) = _
  rw [he]

lemma wrap_interior (ht : 0 < T) (f : Field) (hx : x.2 ∈ Ioo 0 T) :
    wrap ht f =ᶠ[𝓝 x] f := by
  filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)] with y hy
  exact wrap_value ht f (Ioo_subset_Ico_self hy)

lemma wrap_seam (ht : 0 < T) (hf : testOn (rect R 0 T) f) (hx : x.2 = 0) :
    wrap ht f =ᶠ[𝓝 x] fun _ => 0 := by
  have hz : f =ᶠ[𝓝 x] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => (hf.2.2 h).2.1.ne hx.symm)
  have hu : f =ᶠ[𝓝 (x.1,x.2+T)] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => (hf.2.2 h).2.2.ne (by simp [hx]))
  have hc : Continuous (fun z : Pt => (z.1,z.2+T)) := by fun_prop
  have hx' : x.2 ∈ Ioo (-T) T := by rw [hx]; exact ⟨neg_lt_zero.mpr ht,ht⟩
  filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hx'),
    hz,hc.continuousAt.eventually hu] with y hy hy₀ hy₁
  rcases le_or_gt 0 y.2 with h|h
  · exact (wrap_value ht f ⟨h,hy.2⟩).trans hy₀
  have hp := congrFun (wrap_per ht f) y
  exact hp.symm.trans ((wrap_value ht f (x:=(y.1,y.2+T))
    ⟨by dsimp; linarith [hy.1],by dsimp; linarith⟩).trans hy₁)

lemma regular (ht : 0 < T) (hf : testOn (rect R 0 T) f) :
    CylStrip.Smooth T (wrap ht f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,wrap_per ht f⟩
  intro p
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico ht p.2 0
  rw [zero_add,sub_eq_add_neg,← neg_smul] at hk
  let G := fun z : Pt => (z.1,z.2+(-k) • T)
  have hs : ContDiffAt ℝ ∞ (wrap ht f) (G p) := by
    rcases hk.1.eq_or_lt with he|he
    · exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (wrap_seam ht hf he.symm)
    exact hf.1.contDiffAt.congr_of_eventuallyEq (wrap_interior ht f ⟨he,hk.2⟩)
  have he : wrap ht f ∘ G = wrap ht f := (wrap_per ht f).smul_int (-k)
  rw [← he]
  exact hs.comp _ (show ContDiff ℝ ∞ G by unfold G; fun_prop).contDiffAt

lemma compact (hg : g.Admissible) (hh : 0 < h)
    (hf : testOn (rect (1/√h) 0 (g.ell/h)) f) :
    WaveTube.Compact g h (wrap (div_pos hg.length hh) f) := by
  refine ⟨regular _ hf,fun p hp => ?_⟩
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hp
  change f (p.1,toIcoMod (div_pos hg.length hh) 0 p.2) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro he
  have h₁ : |p.1| < 1/√h := (hf.2.2 he).1
  exact hp.not_gt ((lt_div_iff₀' (sqrt_pos.mpr hh)).mp h₁)

end Tangential.IndexSpectrum
