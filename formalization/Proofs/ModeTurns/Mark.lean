module
public import Proofs.MomentData.Read

/-! Transport the markings from an almost-everywhere representative to any smooth eigenfunction. -/
@[expose] public noncomputable section
namespace Tangential.ModeTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation Turns
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R r u f v : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {x y : space b} {n : ℕ}


def Marking (g : Geometry) (c : Cells) (ξ : Line) (h : ℝ) (u R : Field) (η a : ℝ) :=
  ∀ w, g.reflectedMode h u R η a w → ∃ f : Field,
    ContDiffOn ℝ ∞ f g.Ω ∧ f =ᵐ[μ g.Ω] w.1.1 ∧ g.Marked c ξ h R f η

lemma data_congr (b : Setup g h R) (hf : Regular g f) (hv : Regular g v)
    (he : f =ᵐ[μ g.Ω] v) (η : ℝ) :
    g.pData h R f η = g.pData h R v η := by
  funext t
  simp only [Geometry.pData,project_congr b (TubeLap.base b) hf hv he,
    project_congr b (TubeLap.base b).x hf hv he]

lemma gaussian_congr (b : Setup g h R) (hξ : GaussianCutoff ξ) (hf : Regular g f)
    (hv : Regular g v) (he : f =ᵐ[μ g.Ω] v) (c : Cells) :
    g.dataPair c ξ h f = g.dataPair c ξ h v := by
  funext t
  simp only [Geometry.dataPair,TraceTurn.gaussian b hξ,
    project_congr b (TraceTurn.profile b hξ c) hf hv he]

structure Reads (b : Setup g h R) (S : Wall.System g h u) (η a : ℝ)
    (x : space b) (f : Field) : Prop where
  regular : Regular g f
  rep : ⇑(first b x) =ᵐ[μ g.Ω] f
  eigen : PairSpace.Eigen b S η a x

lemma Reads.mark (k : Reads b S η a x f) (hξ : GaussianCutoff ξ)
    (hη : η ∈ Icc (0:ℝ) 1) (hm : Marking g c ξ h u R η a)
    (hp : 0 < ‖injection b η x‖^2) : g.Marked c ξ h R f η := by
  obtain ⟨v,hv,hr,ht⟩ := hm _ (((chosen x).mode S hη).mpr ⟨hp,k.eigen⟩)
  have he : f =ᵐ[μ g.Ω] v := k.rep.symm.trans hr.symm
  have hw : Regular g v := ⟨hv,k.regular.mem.ae_eq he⟩
  simpa only [Geometry.Marked,data_congr b k.regular hw he,gaussian_congr b hξ k.regular hw he]
    using ht

end Tangential.ModeTurns
