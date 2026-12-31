module
public import Proofs.ModeAxis.Potential
public import Proofs.Data.Axis

/-! Compact test limits from convergence at moving points. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeChart ModeWindow ModeCompact ModeScale ModeIntegral ModeAxis
open Wall.Blowup Deformation

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {k : ℝ} {B K : ℝ} {A : ℝ → Field} {m : ℕ}

variable {R₀ : Solutions}
variable {φ ψ : Field} {L : ℝ} {b : ModePeak.Bounds L}

lemma follows_subseq (hf : Follows F f) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    Follows (F ∘ σ) f := by
  intro x X hx
  let a := Function.extend σ X (fun _ => x)
  have ha : Tendsto a atTop (𝓝 x) := by
    intro S hS
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hx.eventually hS)
    refine eventually_atTop.2 ⟨σ N,fun i hi => ?_⟩
    change a i ∈ S
    by_cases he : ∃ j, σ j = i
    · obtain ⟨j,rfl⟩ := he
      rw [show a (σ j) = X j from hs.injective.extend_apply _ _ _]
      exact hN _ (hs.le_iff_le.mp hi)
    rw [show a i = x from Function.extend_apply' _ _ _ he]
    exact mem_of_mem_nhds hS
  refine ((hf x a ha).comp hs.tendsto_atTop).congr fun n => ?_
  simp only [Function.comp_apply,a,hs.injective.extend_apply]

lemma limited (hf : Follows F f) : Limited F := by
  intro S hS
  by_contra hn
  have he (i : ℕ) : ∃ j ≥ i, ∃ p ∈ S, (i:ℝ)+1 < |F j p| := by
    by_contra! h
    exact hn ⟨i+1,by positivity,eventually_atTop.2 ⟨i,h⟩⟩
  choose σ hσ X hX hbad using he
  obtain ⟨z,_,ψ,hψ,hz⟩ := hS.tendsto_subseq hX
  obtain ⟨τ,hτ,ht⟩ := strictMono_subseq_of_id_le (u:=σ ∘ ψ)
    (fun i => (hψ.id_le i).trans (hσ _))
  have hl := (follows_subseq hf ht z _ (hz.comp hτ.tendsto_atTop)).abs
  have hk : Tendsto (fun n => (ψ (τ n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hψ.comp hτ).tendsto_atTop
  obtain ⟨n,hu,hd⟩ := ((hl.eventually (gt_mem_nhds (lt_add_one _))).and
    (hk.eventually (eventually_gt_atTop |f z|))).exists
  change |F (σ (ψ (τ n))) (X (ψ (τ n)))| < |f z|+1 at hu
  exact (not_lt.mpr (add_le_add_left hd.le 1)) ((hbad _).trans hu)

lemma against (hf : Follows F f) (hs : ∀ n, Continuous (F n))
    (hp : Continuous φ) (hk : HasCompactSupport φ) :
    Tendsto (fun n => ∫ p, F n p * φ p) atTop (𝓝 (∫ p, f p * φ p)) := by
  obtain ⟨B,_,he⟩ := limited hf _ hk.isCompact
  refine tendsto_integral_filter_of_dominated_convergence (fun p => B * |φ p|)
    (Eventually.of_forall fun n => ((hs n).mul hp).aestronglyMeasurable) ?_
    ((hp.integrable_of_hasCompactSupport hk).abs.const_mul _)
    (Eventually.of_forall fun p => (hf.point p).mul_const _)
  filter_upwards [he] with n hn
  filter_upwards with p
  by_cases hx : p ∈ tsupport φ
  · rw [norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hn p hx) (abs_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hx]

end Tangential.ModeWeak
