module
public import Proofs.ForcedLimit.Frozen

/-! Sequences violating a Gaussian estimate, normalized at selected peaks. -/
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


structure Run (g : Geometry) (c : Cells) (A : ℝ → Field) (B : ℝ) (H : Steps)
    (U V F R₀ : Solutions) (ξ : Line) (M : Steps) {L : ℝ} (b : ModePeak.Bounds L)
    (σ : Line) (T : ℕ → Line) (Q : ℕ → Pt) (K : ℝ) : Prop where
  geo : g.Admissible
  planar : c.Planar
  upper : g.Upper c A
  size : 0 < B
  sequence : g.SequenceBound A B H U
  sections : g.Sections c A H U R₀
  cutoff : GaussianCutoff ξ
  step : ∀ n, ModeBounds.SmallStep g (H n)
  setup : ∀ n, Setup g (H n) (R₀ n)
  reg : ∀ n, ContDiffOn ℝ ∞ (V n) g.Ω
  marks : ∀ n, M n ∈ Icc 0 g.ell
  weights : Weights g c A H U σ T L
  peaks : ∀ n, Marked g (H n) (V n) (F n) b (T n) (M n) K (H n) (Q n)
  small : ∀ n, mag (g.dataPair c ξ (H n) (F n) (M n)) ≤
    H n * |ModePeak.height g (H n) (F n) (Q n)|

namespace Run
variable (e : Run g c A B H U V F R₀ ξ M b σ T Q K)
include e

lemma subseq (hn : StrictMono N) :
    Run g c A B (H ∘ N) (U ∘ N) (V ∘ N) (F ∘ N) (R₀ ∘ N) ξ (M ∘ N)
      b σ (T ∘ N) (Q ∘ N) K :=
  ⟨e.geo,e.planar,e.upper,e.size,
    ⟨e.sequence.1.comp hn.tendsto_atTop,hn.tendsto_atTop.eventually e.sequence.2⟩,
    ModePeak.sections_subseq e.sections hn,e.cutoff,fun _ => e.step _,fun _ => e.setup _,
    fun _ => e.reg _,fun _ => e.marks _,e.weights.subseq hn,fun _ => e.peaks _,fun _ => e.small _⟩

lemma center (hy : Tendsto (base Q) atTop (𝓝 y)) : TubeLimit.Center g H (base Q) y :=
  ⟨e.geo,fun n => (e.step n).pos,e.sequence.1,hy⟩

lemma control (n : ℕ) :
    Control g (H n) (V n) (F n) b (base Q n) (inverse g H F Q n) :=
  (e.peaks n).control

lemma quiet : Quiet g H (inverse g H F Q) H V F := by
  intro n q hq
  exact ((e.peaks n).force hq).trans (mul_le_of_le_one_right (e.step n).pos.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b.apos.le)
      (abs_nonneg _))))

lemma locations : ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ y s : ℝ,
    Tendsto (base (Q ∘ N)) atTop (𝓝 y) ∧ Tendsto (fun n => (Q (N n)).2) atTop (𝓝 s) := by
  have hl (n) : base Q n ∈ Icc (-g.ell) (2*g.ell) := by
    have h : base Q n ∈ ModePeak.arc g (M n) := (e.peaks n).peak.base
    exact ⟨by linarith only [h.1,(e.marks n).1],by linarith only [h.2,(e.marks n).2]⟩
  obtain ⟨y,_,i,hi,hy⟩ := isCompact_Icc.tendsto_subseq hl
  have ht (n) : (Q (i n)).2 ∈ Icc (-b.B) b.B := abs_le.mp (e.peaks _).bound
  obtain ⟨s,_,j,hj,hs⟩ := isCompact_Icc.tendsto_subseq ht
  exact ⟨i ∘ j,hi.comp hj,y,s,hy.comp hj.tendsto_atTop,hs⟩

lemma normalizes (P : Wall.Layer.Patch g) (n : ℕ) :
    ModeWindow.normalized P H F Q n ((Q n).2,0) = 1 := by
  have ht : ModeChart.pair (H n) (base Q n) ((Q n).2,0) = Q n := by simp [ModeChart.pair,base]
  have h := (e.peaks n).peak
  have hb : Q n ∈ cover g (H n) := ModePeak.core_mem e.geo h.inner _
  change windowed P _ _ _ _ _ = 1
  rw [window_value P (ht.symm ▸ hb),ht]
  exact inv_mul_cancel₀ (abs_pos.mp h.positive)

end Run

end Tangential.ForcedLimit
