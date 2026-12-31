module
public import Proofs.PairLimit.Exclude

/-! A lower bound for section data of the specified difference of physical solutions. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight ForcedLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}

variable {D₀ : Field} {d C : ℝ}

open ModePeak

lemma regular (hg : g.Admissible) (hu : g.Solution h u) (hv : g.Solution h v) :
    ContDiffOn ℝ ∞ (midpot g h u v) g.Ω :=
  (((hu.potential_smooth hg).add (hv.potential_smooth hg)).div_const _).mono subset_closure

theorem along (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (ht : g.SequenceBound A B H G) (hξ : GaussianCutoff ξ)
    (h₀ : c.μ / √c.v₀ < σ 0) (hw : Weights g c A H U σ T L)
    (hd : 0 < d) (hC : 0 < C) :
    ∀ᶠ n in atTop, Trial g (H n) (means g H U G n) (diffs A H U G n) d C 1 L (L*g.ell) (H n) →
      ∀ m ∈ Icc 0 g.ell, H n*g.supNorm (diffs A H U G n) <
        exp ((L*g.ell+g.r₀)/H n) * mag (g.dataPair c ξ (H n) (diffs A H U G n) m) := by
  obtain ⟨R₀,hr⟩ := SectionCut.sections hc hg hu hB hs
  obtain ⟨b,rfl,rfl,ha,_,hsel⟩ := ForcedPeak.select hg hd hC one_pos hw.pos
  have sel := hs.1.eventually (hsel.and Wall.Jet.small_one)
  have hv : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (means g H U G n) g.Ω :=
    (hs.2.and ht.2).mono fun n hn => regular hg hn.1.1 hn.2.1
  by_contra! hn
  have hh := hn.and_eventually ((hs.1.eventually (ModeBounds.small_step hg)).and
    (hr.1.and (hv.and sel)))
  obtain ⟨i,hi,he⟩ := frequently_iff_seq_forall.mp hh
  obtain ⟨j,_,hN⟩ := strictMono_subseq_of_tendsto_atTop hi
  let N := i ∘ j
  choose M hM hbad using fun n => (he (j n)).1.2
  have h (n) := (he (j n)).2
  have hp (n) : ∃ p, Marked g (H (N n)) (means g H U G (N n)) (diffs A H U G (N n))
      b (T (N n)) (M n) (L*g.ell) (H (N n)) p :=
    (h n).2.2.2.1 (he (j n)).1.1 ⟨(h n).1.pos.le,(h n).2.2.2.2.2⟩ (hw.scale (N n))
      (reach hg (hw.scale (N n)) hw.pos _)
  choose Q hQ using hp
  refine impossible (U:=U ∘ N) (R₀:=R₀ ∘ N) (Q:=Q) (b:=b) (ξ:=ξ) (T:=T ∘ N)
    (M:=M) (K:=L*g.ell) h₀ (restrict ht hN) ⟨hg,hc,hu,hB,restrict hs hN,
      ModePeak.sections_subseq hr hN,hξ,fun n => (h n).1,fun n => ⟨⟨hg,(h n).1.pos⟩,(h n).2.1⟩,
      fun n => (h n).2.2.1,hM,hw.subseq hN,hQ,fun n => low (hQ n) ?_⟩
  rw [ha,one_mul]
  exact hbad n

end Tangential.PairLimit
