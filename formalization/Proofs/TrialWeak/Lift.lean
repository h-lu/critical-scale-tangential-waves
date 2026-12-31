module
public import Proofs.TrialWeak.Constant

/-! Testing both weak derivatives and comparing the one-dimensional forms. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect
variable {u : LineJet} {φ U : Field} {V : Line} {k d : ℝ}

lemma lift_domain (h : LineDomain ray u) : StripTest Trials.strip (lift u) := by
  have hc := lift_confined h
  refine ⟨⟨Wall.loc hc.1.1,Wall.loc hc.1.2.1,Wall.loc hc.1.2.2,fun φ hφ => ?_⟩,hc⟩
  have i₁ := hc.1.2.1.integrable_mul (Wall.testL ⟨φ,hφ⟩)
  have i₂ := hc.1.1.integrable_mul (Wall.testX ⟨φ,hφ⟩)
  have i₃ := hc.1.1.integrable_mul (Wall.testY ⟨φ,hφ⟩)
  rw [strip_prod] at i₁ i₂ i₃ ⊢
  constructor
  · erw [integral_prod_symm _ i₁,integral_prod_symm _ i₂,← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    obtain ⟨hr,hs,ht⟩ := normal_slice hφ y
    exact h.2.2.2 _ hr hs ht
  change (∫ p, (0:ℝ)*φ p ∂(volume.restrict ray).prod (volume.restrict half)) =
    -(∫ p, u.1 p.1 * dy φ p ∂(volume.restrict ray).prod (volume.restrict half))
  erw [integral_prod _ i₃]
  simp only [Pi.mul_apply,zero_mul,integral_zero]
  symm
  rw [neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  change (∫ y in half, u.1 x * dy φ (x,y)) = 0
  rw [integral_const_mul,angular_slice hφ,mul_zero]

lemma lift_upper (h : Growth U) (hu : LineDomain ray u)
    {B : ℝ} (hB : ∀ p, |U p| ≤ |p.1| + B) (k : ℝ) :
    q k U (lift u) ≤ π * lineQ ray (fun s => 2*(|s| + B)) u := by
  let V := liftLine (fun s => |s|+B)
  have hv : Growth V := ⟨continuous_fst.abs.add continuous_const,|B|,fun p =>
    (abs_add_le ..).trans_eq (by rw [abs_abs])⟩
  rw [← lift_q u k (fun s => |s|+B)]
  have hm := lift_domain hu
  refine setIntegral_mono_on (int_density h hm k) (int_density hv hm k) strip_open.measurableSet
    (fun p _ => add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB p)) (by norm_num)) (sq_nonneg _)

lemma strip_tests (h : Growth U)
    (ht : ∀ B : ℝ, TwoTests (LineDomain ray) (lineMass ray) (lineQ ray (fun s => 2*(|s|+B))))
    (k : ℝ) :
    TwoTests (StripTest Trials.strip) (fun v => sqMass Trials.strip v.1) (q k U) := by
  obtain ⟨B,hB⟩ := h.bound
  obtain ⟨b,c,t,ht⟩ := ht B
  refine ⟨lift b,lift c,t,fun x y hxy => ?_⟩
  obtain ⟨hu,hp,hq⟩ := ht x y hxy
  have he : x • lift b + y • lift c = lift (x • b + y • c) := by rw [map_add,map_smul,map_smul]
  simp only [he,Below,lift_sq,mul_left_comm t]
  refine ⟨lift_domain hu,mul_pos pi_pos hp,?_⟩
  exact (lift_upper h hu hB k).trans_lt (mul_lt_mul_of_pos_left hq pi_pos)

lemma Certified.line_bound {s : Finset ℕ} {r : ℕ → Idx} {a : Vec}
    (h : Certified k d (liftLine V) s r a) (hu : LineDomain ray u)
    (hz : constraint s r a (scaled (lift u).1) = 0) :
    d * lineMass ray u ≤ lineQ ray (fun x => 2*V x) u := by
  have hh := h.bound (lift_domain hu) hz
  rw [lift_q,lift_sq,mul_left_comm d] at hh
  exact (mul_le_mul_iff_right₀ pi_pos).mp hh

end Tangential.TrialWeak
