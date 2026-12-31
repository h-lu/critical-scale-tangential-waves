module
public import Proofs.LiftGap.Scale

/-! The cost of adding a smooth compact multiple of the normalized translation. -/
@[expose] public noncomputable section
namespace Tangential.LiftGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation HalfGap Ends EvenGap WholeGap
open Transverse MovingTest GrowingFlux

variable {c : Cells} {W U Z f : Field} {v : Jet} {p : Line}

lemma quad_add (hc : c.Lines) (hw : PositiveCell c.upper W) (hv : CellForm none v)
    (hf : CellForm none (jet f)) :
    frozenQ c W (v+jet f) = frozenQ c W v + frozenQ c W (jet f) +
      2 * (∫ x, pairing c W v f x) := by
  have h1 := plane_int hc hw (hv.add hf)
  have h2 := plane_int hc hw hv
  have h3 := plane_int hc hw hf
  rw [plane_E,plane_E,plane_E,← sub_eq_iff_eq_add']
  have hh := integral_sub' h1 (h2.add h3)
  rw [integral_add' h2 h3] at hh
  rw [← hh,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [E,jet,pairing,Pi.add_apply,Pi.sub_apply,Prod.fst_add,Prod.snd_add]
  ring

lemma window_form (hv : CellForm none v) : localForm v := by
  intro T _
  exact restrict_test isOpen_univ (isOpen_lt continuous_snd.abs continuous_const)
    (subset_univ _) ⟨hv.1,hv.2.1⟩

lemma cut_energy (hc : c.Lines) (hw : PositiveCell c.upper W)
    (a : Translation (potential c W) Z U) (hp : compactLine p) :
    frozenQ c W (jet (transverse p * U)) =
      ∫ z, (deriv p z * proj Z U z)^2 := by
  have hu := regular_good (good_of_rapid a.rapid)
  have hl : op (potential c W) U = 0 := sub_eq_zero.mpr a.eq.symm
  rw [plane_E,localize hu hp (plane_int hc hw (hu.cut hp)) (by rw [hl,mul_zero]; exact MemLp.zero)]
  rw [hl,mul_zero,show MovingTest.pair (transverse p*U) 0 = 0 by simp [MovingTest.pair],
    zero_add,sqMass,Measure.restrict_univ]
  refine (integral_prod_symm _ (GrowingSmooth.cut_mem hu.val hp.der).integrable_sq).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have he (s) : U (s,z) = proj Z U z * Z (s,z) := a.aligned _
  simp only [Pi.mul_apply,transverse,he,← mul_assoc,mul_pow,integral_const_mul]
  rw [show (∫ s, Z (s,z)^2) = 1 by simpa only [sq,proj] using a.frame.unit z,mul_one]

lemma cut_cross (a : Translation (potential c W) Z U) (hv : CellForm none v)
    (ho : ∀ᵐ z : ℝ, proj Z v.1 z = 0) (hp : compactLine p) :
    (∫ x, pairing c W v (transverse p * U) x) =
      -2 * ∫ z, deriv p z * proj Z U z * proj (dy Z) v.1 z := by
  have h := window_form hv
  have hf := good_of_rapid a.rapid
  have hg := hf.mul_left (transverse_growth hp)
  have hs := compactZ hp U
  rw [pairing_eq h a.potential hg hs]
  have hi := ((hg.operator a.potential).test (hs.operator _)).int (GrowingWeak.val h)
  refine (integral_prod_symm _ hi).trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ho,(GrowingWeak.val h).slices] with z hz ht
  have ha := (ht.integrable_mul (hf.slice z)).const_mul (-deriv (deriv p) z)
  have hb := (ht.integrable_mul (hf.y.slice z)).const_mul (-2 * deriv p z)
  refine Eq.trans ?_ ((integral_add ha hb).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have hr : op (potential c W) U = 0 := sub_eq_zero.mpr a.eq.symm
    simp only [Pi.mul_apply,op_prod _ hf hp.1,hr,Pi.zero_apply]
    ring
  rw [integral_const_mul,integral_const_mul]
  change -deriv (deriv p) z * proj U v.1 z + (-2 * deriv p z) * proj (dy U) v.1 z = _
  have he : proj U v.1 z = 0 := by
    have hh (s) : U (s,z) = proj Z U z * Z (s,z) := a.aligned _
    change (∫ s, v.1 (s,z) * U (s,z)) = _
    simp only [hh,mul_left_comm (v.1 _) (proj Z U z),integral_const_mul]
    exact mul_eq_zero_of_right _ hz
  rw [he,a.proj_slope ht,hz]
  ring

end Tangential.LiftGap

