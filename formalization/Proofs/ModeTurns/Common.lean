module
public import Proofs.ModeTurns.Linear

/-! All nontrivial modes at a marked level have the same half-turn count. -/
@[expose] public noncomputable section
namespace Tangential.ModeTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation Turns
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R r u f v : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {x y : space b} {n : ℕ}


lemma Reads.zero (k : Reads b S η a x f) (hη : η ∈ Icc (0:ℝ) 1)
    (he : ¬ 0 < ‖injection b η x‖^2) : f =ᵐ[μ g.Ω] 0 := by
  have hz : first b x = 0 := by
    by_contra hn
    exact he ((add_pos_of_pos_of_nonneg
      (mul_pos (weights hη).1 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)))
      (mul_nonneg (weights hη).2 (sq_nonneg _))).trans_eq (PairSpace.square hη x).symm)
  have hr := k.rep
  rw [hz] at hr
  exact hr.symm.trans (Lp.coeFn_zero ..)

lemma Reads.vanish (k : Reads b S η a x f) (hξ : GaussianCutoff ξ)
    (hη : η ∈ Icc (0:ℝ) 1) (hm : Marking g c ξ h u R η a)
    (ht : g.pData h R f η t = 0) (s : ℝ) : g.pData h R f η s = 0 := by
  by_cases he : 0 < ‖injection b η x‖^2
  · exact ((k.mark hξ hη hm he t).2.1 ht).elim
  have hz : Regular g 0 := by simpa only [zero_smul] using k.regular.smul 0
  rw [data_congr b k.regular hz (k.zero hη he)]
  simpa only [zero_smul,add_zero] using data_linear b k.regular k.regular 0 0 η s

def count (g : Geometry) (h : ℝ) (R f : Field) (η : ℝ) :=
  turns g.ell (g.pData h R f η)

lemma common (hf : Reads b S η a x f) (hv : Reads b S η a y v) (hξ : GaussianCutoff ξ)
    (hη : η ∈ Icc (0:ℝ) 1) (hm : Marking g c ξ h u R η a)
    (hp : 0 < ‖injection b η x‖^2) (hq : 0 < ‖injection b η y‖^2) :
    count g h R f η = count g h R v η := by
  apply proportional (TraceTurn.loop b hf.regular.smooth (hf.mark hξ hη hm hp))
    (TraceTurn.loop b hv.regular.smooth (hv.mark hξ hη hm hq))
  intro t l k ht s
  rw [← data_linear b hf.regular hv.regular] at ht ⊢
  exact (hf.linear hv l k).vanish hξ hη hm ht s

end Tangential.ModeTurns
