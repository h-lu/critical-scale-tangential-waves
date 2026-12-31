module
public import Proofs.LevelMode.Run

/-! Any repeated failure of antisymmetric positivity yields a nonzero bounded frozen solution. -/
@[expose] public noncomputable section
namespace Tangential.LevelMode
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelAxis
open TubeWeak TubeSource ModeDecay ModePeak
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a B K d C L : ℝ} {R f u : Field} {v : Jet}
  {A : ℝ → Field} {H E : Steps} {U F R₀ : Solutions}

open ModeAxis ModeCompact ModeScale ModeWindow ModeIntegral Wall.Blowup
variable {r V W φ G₀ : Field} {ρ y s : ℝ} {Y Z : Steps} {Q : ℕ → Pt} {G : Solutions}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds 1} {N : ℕ → ℕ}

variable {D : ℕ → Jet}

lemma constant : Scale (fun _ => 0) 1 :=
  ⟨continuous_const,monotone_const,fun x y => by simp⟩

lemma possible_of_negative (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hB : 0 < B) (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U R₀)
    (hK : 0 < K) (he : ∀ n, |E n| ≤ K) (ha : a ≤ 0) (ht : Tendsto E atTop (𝓝 a))
    (hm : ∀ n, g.reflectedMode (H n) (U n) (R₀ n) 0 (E n) (D n,-D n)) : Possible c := by
  obtain ⟨b,hb⟩ := LevelMode.uniform hg hu hB hs hr hK he
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hb.and (hs.1.eventually (ModeBounds.small_step hg)))
  let i (j : ℕ) := n+j
  have hi : StrictMono i := fun _ _ h => Nat.add_lt_add_left h _
  choose F hf hF using fun j => (hn (i j) (Nat.le_add_right ..)).1 _ (hm _)
  choose Q hq hQ using fun j => (hF j).peaks constant 0
  have e : Run g c A B (H ∘ i) (U ∘ i) (R₀ ∘ i) F (E ∘ i) a (D ∘ i) b Q :=
    ⟨hg,hc,hu,hB,⟨hs.1.comp hi.tendsto_atTop,hi.tendsto_atTop.eventually hs.2⟩,
      sections_subseq hr hi,ha,ht.comp hi.tendsto_atTop,fun j => (hn (i j) (Nat.le_add_right ..)).2,
      hf,⟨hF,fun _ => constant,hq,hQ⟩⟩
  exact e.extract

lemma reduction (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hB : 0 < B) (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U R₀)
    (hf : ¬ ∀ᶠ n in atTop, AntiNonneg g (H n) (U n) (R₀ n)) : Possible c := by
  obtain ⟨K,hK,hb⟩ := LevelMode.bound hg hu hB hs
  have hl : ∃ᶠ n in atTop, ¬ AntiNonneg g (H n) (U n) (R₀ n) := not_eventually.mp hf
  have hh := hl.and_eventually ((hs.2.and hr.1).and hb)
  obtain ⟨i,hi,he⟩ := frequently_iff_seq_forall.mp hh
  obtain ⟨j,_,hN⟩ := strictMono_subseq_of_tendsto_atTop hi
  let M := i ∘ j
  have hneg (n) : ∃ a ∈ Icc (-K) (0:ℝ), ∃ v,
      g.reflectedMode (H (M n)) (U (M n)) (R₀ (M n)) 0 a (v,-v) := by
    obtain ⟨hn,⟨hs',hr'⟩,hb'⟩ := he (j n)
    obtain ⟨S⟩ := system_of_smooth hg hs'.1.1 (hs'.1.potential_smooth hg)
    obtain ⟨a,ha,v,hv,hq,hp⟩ := negative ⟨⟨hg,hs'.1.1⟩,hr'⟩ S hn
    exact ⟨a,⟨le_of_mul_le_mul_right ((hb' v hv.1.1).trans_eq hq) hp,ha.le⟩,v,hv⟩
  choose J hJ D hm using hneg
  obtain ⟨a,ha,k,hk,ht⟩ := isCompact_Icc.tendsto_subseq hJ
  have hM := hN.comp hk
  exact possible_of_negative hc hg hu hB
    (H:=H ∘ M ∘ k) (U:=U ∘ M ∘ k)
    ⟨hs.1.comp hM.tendsto_atTop,hM.tendsto_atTop.eventually hs.2⟩
    (sections_subseq hr hM) hK (fun n => abs_le.mpr ⟨(hJ (k n)).1,(hJ (k n)).2.trans hK.le⟩)
    ha.2 ht (D:=D ∘ k) (fun n => hm (k n))

end Tangential.LevelMode
