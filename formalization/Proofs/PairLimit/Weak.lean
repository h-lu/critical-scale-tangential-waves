module
public import Proofs.PairMode.Existence

/-! Bounded graph sequences have weakly convergent subsequences with strongly convergent masses. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PairSpace PairMode Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℕ → E} {y : E}
  {C : ℝ}

def Weak (x : ℕ → E) (y : E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, Tendsto (fun i => L (x i)) atTop (𝓝 (L y))

lemma radius (hx : ∀ i, ‖x i‖^2 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, ‖K⁻¹ • x i‖ ≤ 1 := by
  let K := √(|C| + 1)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,fun i => ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk),inv_mul_le_iff₀ hk,mul_one]
  exact (le_sqrt (norm_nonneg _) (by positivity)).mpr
    ((hx i).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))

lemma scale {K : ℝ} (hk : 0 < K) (hw : Weak (fun i => K⁻¹ • x i) y) :
    Weak x (K • y) := by
  intro L
  simpa only [map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul]
    using (hw L).const_mul K

lemma select [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hx : ∀ i, ‖x i‖^2 ≤ C) : ∃ y, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Weak (x ∘ σ) y := by
  obtain ⟨K,hK,h⟩ := radius hx
  obtain ⟨z,_,σ,hσ,hw⟩ := weak_subseq h
  exact ⟨_,σ,hσ,scale hK (y:=z) hw⟩

lemma graph_limit {S : Set Pt} (d : Domain S) {v : ℕ → graph S} (hv : ∀ i, ‖v i‖^2 ≤ C) :
    ∃ z, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Weak (v ∘ σ) z ∧
      Tendsto (fun i => J S (v (σ i))) atTop (𝓝 (J S z)) := by
  let : TopologicalSpace.SeparableSpace (graph S) := separable S
  obtain ⟨K,hK,h⟩ := radius hv
  obtain ⟨z,hz,σ,hσ,hw⟩ := weak_subseq h
  refine ⟨K • z,σ,hσ,scale hK hw,?_⟩
  have ht : Tendsto (fun i => J S (K⁻¹ • v (σ i))) atTop (𝓝 (J S z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [← map_sub]
    apply d.strong_limit
    · exact fun i => (norm_sub_le _ _).trans (by linarith [h (σ i)])
    intro L
    simpa only [map_sub,sub_self] using (hw L).sub_const (L z)
  simpa only [map_smul,smul_inv_smul₀ hK.ne'] using ht.const_smul K

end Tangential.PairLimit
