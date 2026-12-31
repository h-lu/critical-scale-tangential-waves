module
public import Proofs.ModeTurns.Persist

/-! Smooth representatives for chosen and limiting modes of the reflected family. -/
@[expose] public noncomputable section
namespace Tangential.ModeTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation Turns
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R r u f v : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {x y : space b} {n : ℕ}


structure Sample (d : Family g h u R) (η a : ℝ) where
  x : space d.tube
  f : Field
  eigen : g.reflectedMode h u R η a (PairSpace.pair x)
  smooth : TubeSource.ClassicalMode g h R (TubeWeak.pot g h u a) η (PairSpace.pair x) f

namespace Sample
variable (s : Sample d η a)

def val := count g h R s.f η

lemma regular : Regular g s.f := Regular.closed d.tube.geo s.smooth.smooth

lemma reads (hη : η ∈ Icc (0:ℝ) 1) : Reads d.tube d.S η a s.x s.f :=
  ⟨s.regular,s.smooth.val.symm,(((chosen s.x).mode d.S hη).mp s.eigen).2⟩

lemma positive (hη : η ∈ Icc (0:ℝ) 1) : 0 < ‖injection d.tube η s.x‖^2 :=
  (((chosen s.x).mode d.S hη).mp s.eigen).1

lemma loop (hξ : GaussianCutoff ξ) (hη : η ∈ Icc (0:ℝ) 1) (hm : Marking g c ξ h u R η a) :
    Loop g.ell (g.pData h R s.f η) :=
  TraceTurn.loop d.tube s.regular.smooth ((s.reads hη).mark hξ hη hm (s.positive hη))

lemma equal (t : Sample d η a) (hξ : GaussianCutoff ξ)
    (hη : η ∈ Icc (0:ℝ) 1) (hm : Marking g c ξ h u R η a) : s.val = t.val :=
  common (s.reads hη) (t.reads hη) hξ hη hm (s.positive hη) (t.positive hη)

end Sample

lemma choose_mode (d : Family g h u R) (hu : g.Solution h u)
    (hη : η ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∃ s : Sample d η (g.reflectedLevel h u R η (n+1)),
      UnitMode d.tube d.S η (g.reflectedLevel h u R η (n+1)) s.x := by
  obtain ⟨x,hx⟩ := PairMode.attain d hη n
  obtain ⟨f,hf⟩ := TubeSource.realize d.tube.geo hu d.tube.input (hx.mode hη)
  exact ⟨⟨x,f,hx.mode hη,hf⟩,hx⟩

end Tangential.ModeTurns
