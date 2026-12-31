module
public import Proofs.ForcedLimit.Exclude

/-! A quantitative lower bound from the absence of bad normalized sequences. -/
@[expose] public noncomputable section
namespace Tangential.ForcedLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}


variable {d C : ℝ}

def Reads (g : Geometry) (c : Cells) (ξ : Line) (T : Line) (h : ℝ) (V : Field)
    (d C a L K : ℝ) :=
  ∀ f, Trial g h V f d C a L K h → ∀ m ∈ Icc 0 g.ell, Reach g T m K →
    h*g.supNorm f < exp ((K+a*g.r₀)/h) * mag (g.dataPair c ξ h f m)

lemma low {τ : Line} (r : Marked g h v f b τ m K ε p)
    (hn : exp ((K+b.a*g.r₀)/h) * mag (g.dataPair c ξ h f m) ≤ h*g.supNorm f) :
    mag (g.dataPair c ξ h f m) ≤ h * |ModePeak.height g h f p| := by
  apply le_of_mul_le_mul_left _ (exp_pos ((K+b.a*g.r₀)/h))
  exact hn.trans ((mul_le_mul_of_nonneg_left r.height_le r.step.pos.le).trans_eq (by ring))

theorem criterion (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (hξ : GaussianCutoff ξ) (hw : Weights g c A H U σ T L)
    (hd : 0 < d) (hC : 0 < C) (ha : 0 < a) (K : ℝ)
    (hv : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (V n) g.Ω)
    (exc : ∀ (N : ℕ → ℕ), StrictMono N → ∀ F R₀ M (b : ModePeak.Bounds L) Q,
      Run g c A B (H ∘ N) (U ∘ N) (V ∘ N) F R₀ ξ M b σ (T ∘ N) Q K → False) :
    ∀ᶠ n in atTop, Reads g c ξ (T n) (H n) (V n) d C a L K := by
  obtain ⟨R₀,hr⟩ := SectionCut.sections hc hg hu hB hs
  obtain ⟨b,rfl,rfl,rfl,_,hsel⟩ := ForcedPeak.select hg hd hC ha hw.pos
  unfold Reads
  by_contra! hn
  have hh := hn.and_eventually ((hs.1.eventually (ModeBounds.small_step hg)).and
    (hr.1.and (hv.and (hs.1.eventually (hsel.and Wall.Jet.small_one)))))
  obtain ⟨i,hi,he⟩ := frequently_iff_seq_forall.mp hh
  obtain ⟨j,_,hN⟩ := strictMono_subseq_of_tendsto_atTop hi
  let N := i ∘ j
  choose F hF M hM hm hbad using fun n => (he (j n)).1
  have h (n) := (he (j n)).2
  have hp (n) : ∃ p, Marked g (H (N n)) (V (N n)) (F n) b (T (N n)) (M n) K (H (N n)) p :=
    (h n).2.2.2.1 (hF n) ⟨(h n).1.pos.le,(h n).2.2.2.2.2⟩ (hw.scale (N n)) (hm n)
  choose Q hQ using hp
  refine exc N hN F (R₀ ∘ N) M b Q ⟨hg,hc,hu,hB,
    ⟨hs.1.comp hN.tendsto_atTop,hN.tendsto_atTop.eventually hs.2⟩,
    ModePeak.sections_subseq hr hN,hξ,fun n => (h n).1,fun n => ⟨⟨hg,(h n).1.pos⟩,(h n).2.1⟩,
    fun n => (h n).2.2.1,hM,hw.subseq hN,hQ,fun n => low (hQ n) (hbad n)⟩

theorem eigen_reads (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (hξ : GaussianCutoff ξ) (hw : Weights g c A H U σ T L)
    (hd : 0 < d) (hC : 0 < C) (ha : 0 < a) (K : ℝ) (hj : Tendsto J atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Reads g c ξ (T n) (H n) (fields g H U J n) d C a L K := by
  refine criterion hc hg hu hB hs hξ hw hd hC ha K
    (hs.2.mono (fun n hn => TubeWeak.regular hg hn.1 _)) ?_
  exact fun _ hn _ _ _ _ _ e => eigen (J:=J ∘ _) e (hj.comp hn.tendsto_atTop)

end Tangential.ForcedLimit
