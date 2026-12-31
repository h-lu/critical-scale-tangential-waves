module
public import Proofs.WaveEquation.Normalize

/-! Classical phase jets of the error agree with the fixed-space solution jets, including the boundary. -/
@[expose] public noncomputable section
namespace Tangential.WaveEquation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

lemma derivative_correction (hs : Solved d h I) (i : ℕ) (δ : ℝ) :
    phaseJet (WaveParam.correction d h I) i δ =
      Wall.extend (readC (Wall.domain d.geo) (iteratedDeriv i (answer d h I) δ)) := by
  funext x
  by_cases hx : x ∈ closure g.Ω
  · let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
    let ev : Wall.Space g.Ω →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨x,hx⟩
    let L := ev.comp (readC (Wall.domain d.geo))
    have he := linear_iterated L hs.1 i
    have ht : (fun t => WaveParam.correction d h I t x) = L ∘ answer d h I :=
      funext fun t => Wall.extend_apply _ hx
    rw [phaseJet,ht,he,Wall.extend_apply _ hx]
    rfl
  have he (j : ℕ) : iteratedDeriv j (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
    induction j with
    | zero => rw [iteratedDeriv_zero]
    | succ j ih => rw [iteratedDeriv_succ,ih]; ext; simp
  simp only [phaseJet,WaveParam.correction,Wall.extend,hx,dite_false,he i]

lemma jet_ae (hs : Solved d h I) (i : ℕ) (δ : ℝ) :
    ⇑(massOf g.Ω (iteratedDeriv i (answer d h I) δ)) =ᵐ[Wall.μ g.Ω]
      phaseJet (WaveParam.correction d h I) i δ := by
  rw [derivative_correction hs]
  exact read_ae _ _

lemma correction_jets (d : Built g c A I₀) (hP : 0 < P) (i : ℕ) :
    Flat fun e h => ∀ I n, Circuit d h 1 I n → h^P ≤ I →
      ∀ δ x, |phaseJet (WaveParam.correction d h I) i δ x| ≤ e := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  let L := readC (Wall.domain d.geo)
  intro m _
  have ht := (WaveParam.result d hP).1.map L
  obtain ⟨C,hC,hb⟩ := WaveGerm.Regime.Rate.tiny_iff.mp (ht.bound i) m
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [along.mp hb,(WaveParam.result d hP).2] with h hu hv I n z hi δ x
  have hs := hv I n z hi
  have he : ‖iteratedDeriv i (L ∘ answer d h I) δ‖ ≤ C * h^m := hu I n z hi δ
  rw [linear_iterated L hs.1] at he
  rw [derivative_correction hs]
  by_cases hx : x ∈ closure g.Ω
  · rw [extend_apply _ hx,← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans he
  simp only [Wall.extend,hx,dite_false,abs_zero]
  exact (norm_nonneg _).trans he

lemma mass_jets (d : Built g c A I₀) (hP : 0 < P) (i : ℕ) :
    Flat fun e h => ∀ I n, Circuit d h 1 I n → h^P ≤ I →
      ∀ δ, ‖massOf g.Ω (iteratedDeriv i (answer d h I) δ)‖ ≤ e := by
  intro m _
  have ht := (WaveParam.result d hP).1.map (massOf g.Ω)
  obtain ⟨C,hC,hb⟩ := WaveGerm.Regime.Rate.tiny_iff.mp (ht.bound i) m
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [along.mp hb,(WaveParam.result d hP).2] with h hu hv I n z hi δ
  have hs := hv I n z hi
  have he : ‖iteratedDeriv i (massOf g.Ω ∘ answer d h I) δ‖ ≤ C*h^m := hu I n z hi δ
  rwa [linear_iterated _ hs.1] at he

end Tangential.WaveEquation
