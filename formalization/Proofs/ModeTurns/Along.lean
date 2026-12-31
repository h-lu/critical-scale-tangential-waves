module
public import Proofs.ModeTurns.Sample

/-! A normalized sequence at marked levels has the same count as the limiting level eventually. -/
@[expose] public noncomputable section
namespace Tangential.ModeTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation Turns
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R r u f v : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {x y : space b} {n : ℕ}

variable {θ A : ℕ → ℝ} {X : ℕ → ℝ → Pt}


lemma along (hu : g.Solution h u) (hξ : GaussianCutoff ξ)
    (ht : Tendsto θ atTop (𝓝 η)) (hη : η ∈ Icc (0:ℝ) 1) (hθ : ∀ i, θ i ∈ Icc (0:ℝ) 1)
    (ha : Tendsto A atTop (𝓝 a))
    (e : ∀ i, Sample d (θ i) (A i)) (s : Sample d η a)
    (hw : Tendsto (fun i => first d.tube (e i).x) atTop (𝓝 (first d.tube s.x)))
    (hm : Marking g c ξ h u R η a) (hn : ∀ i, Marking g c ξ h u R (θ i) (A i)) :
    ∀ᶠ i in atTop, (e i).val = s.val := by
  have hs := strong_of_ae (Z:=fun i => first d.tube (e i).x)
    (fun i => (e i).regular) s.regular (fun i => (e i).smooth.val.symm) s.smooth.val.symm hw
  have k : MomentData.Convergence g h u R θ A η a
      (fun i => PairSpace.pair (e i).x) (PairSpace.pair s.x) (fun i => (e i).f) s.f :=
    ⟨hu,hs,ht,ha,fun i => (e i).smooth,(s.smooth)⟩
  exact stable d.tube.geo.length (fun i => (e i).loop hξ (hθ i) (hn i)) (s.loop hξ hη hm)
    (fun _ _ hy ht => k.data hy ht)

lemma eventual (hu : g.Solution h u) (hξ : GaussianCutoff ξ)
    (ht : Tendsto θ atTop (𝓝 η)) (hη : η ∈ Icc (0:ℝ) 1) (hθ : ∀ i, θ i ∈ Icc (0:ℝ) 1)
    (ha : Tendsto A atTop (𝓝 a))
    (e : ∀ i, Sample d (θ i) (A i)) (s : Sample d η a)
    (he : ∀ i, UnitMode d.tube d.S (θ i) (A i) (e i).x)
    (hm : Marking g c ξ h u R η a) (hn : ∀ i, Marking g c ξ h u R (θ i) (A i)) :
    ∀ᶠ i in atTop, (e i).val = s.val := by
  by_contra! hh
  obtain ⟨σ,hσ,hbad⟩ := frequently_iff_seq_forall.mp hh
  obtain ⟨τ,hτ,y,hy,hw⟩ := PairLimit.converge d (ht.comp hσ) hη (fun i => hθ (σ i))
    (ha.comp hσ) (fun i => he (σ i))
  obtain ⟨v,hv⟩ := TubeSource.realize d.tube.geo hu d.tube.input hy
  let z : Sample d η a := ⟨y,v,hy,hv⟩
  have hφ := hσ.comp hτ.tendsto_atTop
  have hq := along hu hξ (ht.comp hφ) hη (fun i => hθ (σ (τ i))) (ha.comp hφ)
    (fun i => e (σ (τ i))) z hw hm (fun i => hn (σ (τ i)))
  obtain ⟨i,hi⟩ := hq.exists
  exact hbad (τ i) (hi.trans (z.equal s hξ hη hm))

end Tangential.ModeTurns
