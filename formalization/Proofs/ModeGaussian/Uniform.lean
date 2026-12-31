module
public import Proofs.ModeGaussian.Period

/-! Uniform marking for every reflected mode at a vanishing level along a bounded sequence. -/
@[expose] public noncomputable section
namespace Tangential.ModeGaussian
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeScale ModeIntegral ModeAxis ModeTrack
open Wall.Blowup Reflection

variable {g : Geometry} {c : Cells} {h a ρ y s t L B η S : ℝ} {ξ : Line}
  {P : Wall.Layer.Patch g} {H Y Z E D : Steps} {Q : ℕ → Pt} {F R₀ : Solutions}
  {f R : Field} {p : Pt}

open ModePeak ModeWindow ModeWeight TubeSource

variable {A : ℝ → Field} {U : Solutions} {J : Steps} {b : Bounds L}

def GoodAt (g : Geometry) (c : Cells) (ξ : Line) (h : ℝ) (R V : Field)
    {L : ℝ} (b : Bounds L) :=
  ∀ η ∈ Icc (0:ℝ) 1, ∀ w f, ClassicalMode g h R V η w f → Regular g h V f b →
    ∀ m ∈ Icc 0 g.ell, Point g c ξ h R f η m

lemma uniform (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U R₀) (hξ : GaussianCutoff ξ)
    (hj : Tendsto J atTop (𝓝 0)) {σ : Line} {T : ℕ → Line}
    (hw : Weights g c A H U σ T L) (b : Bounds L) :
    ∀ᶠ n in atTop, GoodAt g c ξ (H n) (R₀ n) (fields g H U J n) b := by
  unfold GoodAt
  by_contra! hn
  have hh := hn.and_eventually (hs.1.eventually (ModeBounds.small_step hg))
  obtain ⟨i,hi,he⟩ := frequently_iff_seq_forall.mp hh
  obtain ⟨j,_,hN⟩ := strictMono_subseq_of_tendsto_atTop hi
  let N := i ∘ j
  choose E hE w F hm hf M hM hbad using fun n => (he (j n)).1
  choose Q hq hb using fun n => (hf n).peaks (hw.scale (N n)) (M n)
  have k : Run g c A B (H ∘ N) (U ∘ N) (R₀ ∘ N) F (J ∘ N) E M w b σ (T ∘ N) Q :=
    ⟨hg,hc,hu,hB,⟨hs.1.comp hN.tendsto_atTop,hN.tendsto_atTop.eventually hs.2⟩,
      sections_subseq hr hN,hj.comp hN.tendsto_atTop,fun n => (he (j n)).2,hE,hM,hm,hw.subseq hN,
      ⟨hf,fun n => hw.scale (N n),hq,hb⟩⟩
  obtain ⟨P⟩ := Wall.Layer.patch_exists hg
  obtain ⟨n,h⟩ := hit (k.extract P) hξ
  exact hbad n h

theorem marked (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U R₀) (hξ : GaussianCutoff ξ)
    (hj : Tendsto J atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ η ∈ Icc (0:ℝ) 1, ∀ v,
      g.reflectedMode (H n) (U n) (R₀ n) η (J n) v →
      ∃ f : Field, ContDiffOn ℝ ∞ f g.Ω ∧ f =ᵐ[volume.restrict g.Ω] v.1.1 ∧
        g.Marked c ξ (H n) (R₀ n) f η := by
  obtain ⟨σ,T,L,hw⟩ := weights hc hg A H U
  obtain ⟨b,hb⟩ := ModePeak.uniform hg hu hB hs hr hj hw.pos
  filter_upwards [hb,uniform hc hg hu hB hs hr hξ hj hw b] with n hn he η hη v hv
  obtain ⟨f,hf,hk⟩ := hn η hη v hv
  exact ⟨f,hf.smooth.mono subset_closure,hf.val,fundamental hf.setup (he η hη v f hf hk)⟩

end Tangential.ModeGaussian
