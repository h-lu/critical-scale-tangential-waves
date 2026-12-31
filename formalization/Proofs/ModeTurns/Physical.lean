module
public import Proofs.ModeTurns.Transport

/-! Trace count at the physical endpoint, retaining each given classical representative. -/
@[expose] public noncomputable section
namespace Tangential.ModeTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation Turns
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R r u f v : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {x y : space b} {n : ℕ}


lemma physical_regular (b : Setup g h R) (S : Wall.System g h u) (hu : g.Solution h u)
    (hf : g.Mode h u a f) : Regular g f := by
  obtain ⟨v,hv⟩ := TubeSource.realize b.geo hu b.input (PairMode.lift_mode b S hf)
  have he : v =ᵐ[μ g.Ω] f := hv.val
  have hs := hv.smooth.mono (subset_closure (s:=g.Ω))
  have ho : EqOn f v g.Ω := Measure.eqOn_of_ae_eq he.symm hf.1.2.continuousOn
    hs.continuousOn (by rw [b.geo.isOpen.interior_eq]; exact subset_closure)
  exact ⟨hs.congr ho,hf.2.2.1⟩

lemma physical_read (b : Setup g h R) (S : Wall.System g h u) (hu : g.Solution h u)
    (hf : g.Mode h u a f) :
    ∃ x : space b, Reads b S 1 a x f ∧ 0 < ‖injection b 1 x‖^2 := by
  have he := PairMode.lift_mode b S hf
  obtain ⟨x,hx⟩ := PairSpace.realize b he.1
  obtain ⟨hp,hk⟩ := (hx.mode S ⟨zero_le_one,le_rfl⟩).mp he
  exact ⟨x,⟨physical_regular b S hu hf,hx.first.val,hk⟩,hp⟩

lemma physical_trace (hu : g.Solution h u) (hξ : GaussianCutoff ξ)
    (hm : Marking g c ξ h u R 1 a) (s : Sample d 1 a)
    (hs : s.val = 2*((n+1)/2)) (hf : g.Mode h u a f) :
    g.TraceCount c ξ h (n+1) f := by
  have hη : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨x,hx,hp⟩ := physical_read d.tube d.S hu hf
  exact TraceTurn.trace d.tube hx.regular.smooth hξ (hx.mark hξ hη hm hp)
    ((common hx (s.reads hη) hξ hη hm hp (s.positive hη)).trans hs)

end Tangential.ModeTurns
