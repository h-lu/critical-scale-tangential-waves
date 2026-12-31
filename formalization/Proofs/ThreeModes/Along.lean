module
public import Proofs.ThreeModes.Spread

/-! A spread estimate along arbitrary sequences for any sufficiently small cost radius. -/
@[expose] public noncomputable section
namespace Tangential.ThreeModes
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeSize ForcedPeak Reflection MomentSize
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H : Steps} {U F : Solutions}

variable {S : Wall.System g h u} {r : S.Resolution}
  {i : Fin 3 → ℕ} {w : Fin 3 → Field} {z : Fin 3 → ℝ} {ξ : Line} {y : ℝ}

variable {l : Fin 3 → ℝ}
open ModePeak ModeDecay

open ModeWeight
variable {σ : Line} {T : ℕ → Line} {I : ℕ → ℕ}


lemma vanish (ha : 0 < a) :
    Tendsto (fun h => exp (-a/h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [Function.comp_def,div_eq_mul_inv] using
    Real.tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha))

lemma along (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (hξ : GaussianCutoff ξ)
    (hw : Weights g c A H U σ T L) (ha : 0 < a) (hδ : 0 < δ) (hK : 0 < K)
    (hr : ∀ᶠ n in atTop, ∃ y ∈ Icc 0 g.ell, Reach g (T n) y K)
    (ht : Tendsto (fun n => g.eigenvalue (H n) (U n) (I n+1)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, exp (-price g K a δ/H n) ≤
      g.eigenvalue (H n) (U n) (I n+1+2) - g.eigenvalue (H n) (U n) (I n+1) := by
  obtain ⟨R₀,hR⟩ := SectionCut.sections hc hg hu hB hs
  obtain ⟨Z,hZ,hz⟩ := layer_size hB hu
  obtain ⟨d,C,hd,hC,hv⟩ := bounds hg hZ
  obtain ⟨D,_,he⟩ := ready hg hd hC ha hw.pos hδ
  have hj := ForcedLimit.eigen_reads hc hg hu hB hs hξ hw hd hC ha K ht
  have hp : 0 < price g K a δ := by
    have := hg.tubular.1
    unfold price; positivity
  have ht' := ht.abs
  rw [abs_zero] at ht'
  have h₁ := ht'.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have h₂ := ((vanish hp).comp hs.1).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hr,hR.1,hs.2,hs.1.eventually hz,hs.1.eventually he,hj,h₁,h₂]
    with n hn hR' hu' hz' hb hread hl hcost
  obtain ⟨y,hy,hy'⟩ := hn
  exact spread (R:=R₀ n) ⟨⟨hg,hu'.1.1⟩,hR'⟩ hu'.1 hξ hb (I n) hy' hy hread
    (hv _ hu'.1.1 _ (hz' _ hu')) hl hcost

def UniformWeights (g : Geometry) (c : Cells) (σ : Line) (L : ℝ) :=
  ∀ A H U, ∃ T, Weights g c A H U σ T L

lemma fixed (hc : c.Planar) (hg : g.Admissible) :
    ∃ σ : Line, c.μ / √c.v₀ < σ 0 ∧ ∃ L > 0, UniformWeights g c σ L := by
  obtain ⟨σ,hcont,hpos,h₀,_,he⟩ := hc.growing
  have hs : Rate c σ := ⟨hcont,hpos,he⟩
  obtain ⟨L,hL,hb⟩ := hs.bound hc hg
  refine ⟨σ,h₀,L,hL,fun A H U => ?_⟩
  let G (n : ℕ) := ModeWeight.step hc g σ A n (H n) (U n)
  have hi (n : ℕ) : BoundedStep (G n) L :=
    ⟨meas hc g σ A n _ _,fun y => hb _ _ ((SectionSample.best hc n _).chosen.matched hc.1)⟩
  refine ⟨primitive ∘ G,hs,hL,fun n => (hi n).scale,fun N hn Y y d W h hW t => ?_⟩
  exact slope (G:=G ∘ N) (Y:=Y) (fun n => hi _) d.pos
    (step_limit hc hs d hn.tendsto_atTop h hW) t

theorem spacing (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hξ : GaussianCutoff ξ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ Small fun h => ∀ u, g.BoundedLayer A B h u →
      ∀ i : ℕ, 1 ≤ i → |g.eigenvalue h u i| ≤ δ →
        exp (-C/h) ≤ g.eigenvalue h u (i+2) - g.eigenvalue h u i := by
  obtain ⟨σ,_,L,hL,hw⟩ := fixed hc hg
  let K := L*g.ell
  have hK : 0 < K := mul_pos hL hg.length
  let C := price g K 1 1
  have hC : 0 < C := by
    have := hg.tubular.1
    unfold C price; positivity
  have he : ∃ δ : ℝ, 0 < δ ∧ Small fun h => ∀ u, g.BoundedLayer A B h u →
      ∀ i : ℕ, 1 ≤ i → |g.eigenvalue h u i| ≤ δ →
        exp (-C/h) ≤ g.eigenvalue h u (i+2) - g.eigenvalue h u i := by
    apply TraceWindow.uniform
    intro H U hs I ht
    obtain ⟨T,hT⟩ := hw A H U
    exact along hc hg hu hB hs hξ hT one_pos one_pos hK
      (Eventually.of_forall fun n => ⟨0,⟨le_rfl,hg.length.le⟩,reach hg (hT.scale n) hL 0⟩) ht
  obtain ⟨δ,hδ,hs⟩ := he
  exact ⟨δ,C,hδ,hC,hs⟩

end Tangential.ThreeModes
