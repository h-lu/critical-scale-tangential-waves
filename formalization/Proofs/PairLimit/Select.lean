module
public import Proofs.PairLimit.Bounds

/-! Simultaneous extraction on the first graph coordinate and the weighted pair. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PairSpace PairMode Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}

variable {x y : space b}

variable {S : Wall.System g h u}

variable {d : Family g h u R} {f : Field}

variable {θ A : ℕ → ℝ} {z : graph g.Ω} {X : ℕ → space b}


lemma pair_separable (b : Setup g h R) : TopologicalSpace.SeparableSpace (space b) := by
  let : TopologicalSpace.SeparableSpace (graph g.Ω) := Wall.separable g.Ω
  let : SecondCountableTopology (graph g.Ω) := inferInstance
  let : SecondCountableTopology (PairSpace.Pair g) := WithLp.secondCountableTopology _ _ _
  let : SecondCountableTopology (space b) := inferInstance
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

structure Limits (θ : ℕ → ℝ) (X : ℕ → space b) (z : graph g.Ω) (x : space b) : Prop where
  weak : Weak (fun i => front b (X i)) z
  mass : Tendsto (fun i => first b (X i)) atTop (𝓝 (J g.Ω z))
  weighted : Weak (scaled θ X) x

lemma extract (hθ : ∀ i, θ i ∈ Icc (0:ℝ) 1) (ha : Tendsto A atTop (𝓝 a))
    (hm : ∀ i, UnitMode b S (θ i) (A i) (X i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z x, Limits (θ ∘ σ) (X ∘ σ) z x := by
  let : TopologicalSpace.SeparableSpace (space b) := pair_separable b
  obtain ⟨C,hf,hp⟩ := bounds hθ ha hm
  obtain ⟨z,σ,hσ,hw,hj⟩ := graph_limit S.dom (v:=fun i => front b (X i)) hf
  obtain ⟨x,τ,hτ,hs⟩ := @select (space b) _ PairSpace.innerSpace (scaled θ X ∘ σ) C PairSpace.complete
    (pair_separable b) (fun i => hp (σ i))
  exact ⟨σ ∘ τ,hσ.comp hτ,z,x,fun L => (hw L).comp hτ.tendsto_atTop,
    hj.comp hτ.tendsto_atTop,hs⟩

end Tangential.PairLimit
