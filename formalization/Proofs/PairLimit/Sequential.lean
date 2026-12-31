module
public import Proofs.PairLimit.Restore

/-! Subsequential compactness of normalized reflected modes for the physical mass. -/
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

variable {V : ℕ → space d.tube} {p : space d.tube}


set_option maxHeartbeats 400000 in
theorem converge (d : Family g h u R) {X : ℕ → space d.tube}
    (ht : Tendsto θ atTop (𝓝 η)) (hη : η ∈ Icc (0:ℝ) 1) (hθ : ∀ i, θ i ∈ Icc (0:ℝ) 1)
    (ha : Tendsto A atTop (𝓝 a))
    (hm : ∀ i, UnitMode d.tube d.S (θ i) (A i) (X i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ y : space d.tube,
      g.reflectedMode h u R η a (PairSpace.pair y) ∧
      Tendsto (fun i => first d.tube (X (σ i))) atTop (𝓝 (first d.tube y)) := by
  obtain ⟨σ,hσ,z,x,hl⟩ := extract hθ ha hm
  obtain ⟨y,hy,he⟩ := limit_mode (d:=d) hl (ht.comp hσ.tendsto_atTop) hη
    (fun i => hθ (σ i)) (ha.comp hσ.tendsto_atTop) (fun i => hm (σ i))
  refine ⟨σ,hσ,y,he,?_⟩
  change Tendsto _ _ (𝓝 (J g.Ω (front d.tube y)))
  exact (congrArg (fun w => Tendsto (fun i => first d.tube (X (σ i))) atTop (𝓝 w))
    (congrArg (J g.Ω) hy)).mpr hl.mass

end Tangential.PairLimit
