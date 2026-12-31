module
public import Proofs.ScalarRow.Anti

/-! Equality of the two graph coordinates and exact scalar reconstruction of the lower modes. -/
@[expose] public noncomputable section
namespace Tangential.ScalarRow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a k η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}


def Symmetric (x : space b) := front b x = back b x

lemma Symmetric.pure (hx : Symmetric x) : front b x ∈ LevelPure.space b := by
  have h₁ : (2:ℝ)⁻¹ • (front b x + back b x) ∈ LevelPure.space b := x.property.1
  unfold Symmetric at hx
  rwa [← hx,← two_smul ℝ _,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h₁

lemma symmetric (S : Wall.System g h u) (k : Ready g c ξ h u R n) (ha : a ≤ path g h u R n 0)
    (he : g.reflectedMode h u R 0 a (PairSpace.pair x)) : Symmetric x := by
  let z := (2:ℝ)⁻¹ • (front b x - back b x)
  have hr : Rep z (DeformGap.delta (PairSpace.pair x).1 (PairSpace.pair x).2) := by
    have hh := ((chosen x).first.add ((chosen x).second.smul (-1))).smul (2:ℝ)⁻¹
    simp only [neg_one_smul,← sub_eq_add_neg] at hh
    exact hh
  have ht : J g.Ω z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (hr.mass.trans (extinct b S k ha he)))
  have hz : z = 0 := J_injective b.geo.isOpen (ht.trans (map_zero (J g.Ω)).symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))

def Represents (x : space b) (q : Line) :=
  Symmetric x ∧ Scalar g.ell q ∧ Rep (front b x) (jet (LevelPure.lift g h R q))

lemma project (b : Setup g h R) (hq : Scalar g.ell q) :
    g.projected h R (LevelPure.lift g h R q) = q := by
  funext y
  have hh := hq.test (TubeLap.base b)
  change g.sectionPair h _ R y = q y
  have ht := TubeWeak.factor_out g h y R R q
  rw [b.unit,mul_one] at ht
  refine Eq.trans ?_ ht
  rw [fiber_eq,fiber_eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem normal_open.measurableSet] with s hs
  rw [Reflection.inner,LevelPure.lift,hh.pull b (p:=(y,s)) hs]
  rfl

lemma of_read (hx : Symmetric x) (hf : MomentSize.Regular g f)
    (hr : ⇑(first b x) =ᵐ[μ g.Ω] f) : Represents x (g.projected h R f) := by
  have hq := MomentSize.scalar b (TubeLap.base b) hf
  exact ⟨hx,hq,LevelPure.reconstruct b (represents _) hx.pure hq
    (TubeSource.projected_ae b hr (TubeLap.base b))⟩

lemma to_scalar (S : Wall.System g h u) (k : Ready g c ξ h u R n)
    (ha : a ≤ path g h u R n 0)
    (he : g.reflectedMode h u R 0 a (PairSpace.pair x)) : ∃ p, Represents x p := by
  obtain ⟨f,hf⟩ := TubeSource.realize b.geo k.solution b.input he
  exact ⟨_,of_read (symmetric S k ha he)
    (MomentSize.Regular.closed b.geo hf.smooth) hf.val.symm⟩

end Tangential.ScalarRow
