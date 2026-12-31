module
public import Proofs.IndexTube.Rate

/-! Every moving centre of the given stress subsequence supplies a usable block. The whole-subsequence integral is rigid at zero. -/
@[expose] public noncomputable section
namespace Tangential.IndexTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube Tangential.Geometry SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {i j m : ℕ} {C B T M R l ε e z D α β k w v : ℝ}
    {u f W : Field} {L Y Z₁ : Steps} {U : Solutions} {φ ψ : ℕ → ℕ} {X : ℕ → Pt} {H : Line}

lemma covers (d : Built g c A I₀) (hb : 0 < B) (hs : g.SequenceBound A B L U)
    (ht : g.StressLimits c A L U H) : Covers (seq g L U) L g.ell (densityK g c H) := by
  intro φ hφ Y y _ hy ε hε
  let Z := centers (L ∘ φ) Y
  have hz : Tendsto Z atTop (𝓝 y) := hy
  obtain ⟨ψ,hψ,W,hW⟩ := (ht.2.2.2 φ hφ y Z hz).1
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have hc : Tendsto (centers (L ∘ σ) (Y ∘ ψ)) atTop (𝓝 y) := hz.comp hψ.tendsto_atTop
  have hw : LocalSmooth (TubeLimit.seen g A (L ∘ σ) (centers (L ∘ σ) (Y ∘ ψ)) (U ∘ σ)) W := hW
  obtain ⟨_,h₁,h₂,h₃⟩ := (ht.2.2.2 σ hσ y _ hc).2 W hw
  have hnear := near_data d hb (SelectStress.restrict hs hσ) hc hw
  have hr := inv_pos.mpr (scale_pos d.geo y)
  refine ⟨ψ,hψ,?_⟩
  rw [density_eq]
  exact fits hr (attain d (ht.2.2.1 y) hnear h₁ h₂ h₃ (mul_pos hε hr) _)

lemma density_pos (d : Built g c A I₀) (ht : g.StressLimits c A L U H) (y : ℝ) :
    0 ≤ densityK g c H y ∧ (densityK g c H y = 0 → H y = 0) := by
  rw [density_eq]
  obtain ⟨h₁,h₂⟩ := ht.2.2.1 y
  rcases h₁.eq_or_lt with he|he
  · rw [← he,rate_zero d,zero_div]
    simp
  have hh := div_pos (rate_pos d ⟨he,h₂⟩) (inv_pos.mpr (scale_pos d.geo y))
  exact ⟨hh.le,fun hz => (hh.ne' hz).elim⟩

lemma zero (d : Built g c A I₀) (ht : g.StressLimits c A L U H) (he : g.indexDensity c H = 0) :
    ∀ y, H y = 0 := by
  have hc := density_cont d ht
  have hl := d.geo.length
  rw [← density_integral] at he
  have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hl.le
    (Eventually.of_forall (fun x => (density_pos d ht x).1))
    (hc.intervalIntegrable _ _)).mp he
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hz
  have hu : EqOn (densityK g c H) 0 (Icc 0 g.ell) :=
    Measure.eqOn_of_ae_eq hz hc.continuousOn continuous_zero.continuousOn
      (by rw [interior_Icc,closure_Ioo hl.ne])
  intro y
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hl y 0
  rw [zero_add] at hm
  have h₀ := (density_pos d ht _).2 (hu (Ico_subset_Icc_self hm))
  rwa [(ht.2.1.zsmul m).sub_eq y] at h₀

end Tangential.IndexTube
