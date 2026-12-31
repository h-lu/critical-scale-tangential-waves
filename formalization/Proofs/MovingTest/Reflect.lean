module
public import Proofs.MovingTest.Axis

/-! Reflection on moving moments and their unique weak derivatives. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g R W V : Field} {v : Double} {c : Cells} {η : ℝ} {p q r t : Line}

lemma line_congr (he : p =ᵐ[volume] q) (r : Line) : line p r = line q r :=
  integral_congr_ae (he.mono fun _ h => congrArg (· * _) h)

lemma speed_unique (h : LineForm.Weak p q) (k : LineForm.Weak r t)
    (he : p =ᵐ[volume] r) : q =ᵐ[volume] t := by
  have hh := (h.congr_ae (ae_restrict_of_ae he)).ae_eq k
  simpa using hh

lemma reflect_proj (h : WeakZero c W R η v) (hR : Good R) (hf : Good f) :
    ∀ᵐ z, proj f v.2.1 z = 2 * proj R v.1.1 z * proj R f z - proj f v.1.1 z := by
  have hs : ∀ᵐ z, ∀ᵐ s, v.2.1 (s,z) = reflect R v.1.1 (s,z) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h.2.2.1)
  filter_upwards [hs,(val h.1).slices] with z hz hv
  have hi := ((hf.mul hR).int z).const_mul (2 * proj R v.1.1 z)
  have hj := hv.integrable_mul (hf.slice z)
  unfold proj
  rw [← integral_const_mul]
  erw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards [hz] with s he
  change v.2.1 (s,z) * f (s,z) =
    2 * proj R v.1.1 z * (f (s,z) * R (s,z)) - v.1.1 (s,z)*f (s,z)
  rw [he]
  simp only [reflect]
  ring

lemma reflect_speed (h : WeakZero c W R η v) (hR : Good R) (hn : ∀ z, proj R R z = 1) :
    speed R v.2 =ᵐ[volume] speed R v.1 ∧ speed (dy R) v.2 =ᵐ[volume] -speed (dy R) v.1 := by
  constructor
  · refine speed_unique (weak_proj h.2.1 hR) (weak_proj h.1 hR) ?_
    filter_upwards [reflect_proj h hR hR] with z he
    rw [he,hn]
    ring
  refine speed_unique (weak_proj h.2.1 hR.y) (weak_proj h.1 hR.y).neg ?_
  filter_upwards [reflect_proj h hR hR.y] with z he
  rw [he,proj_symm R (dy R),proj_normal hR hn,Pi.neg_apply]
  ring

lemma reflect_pair (h : WeakZero c W R η v) (hR : Good R) (hf : Good f) (hs : CompactZ f) :
    pair v.2.1 f = 2*line (proj R v.1.1) (proj R f) - pair v.1.1 f := by
  have hi := (hf.test hs).int (val h.1)
  have hj := (hf.test hs).int (val h.2.1)
  have hh := (line_int (proj_loc (val h.1) hR) (hs.projected hf hR)).const_mul 2
  refine (integral_prod_symm _ hj).trans ?_
  rw [show pair v.1.1 f = ∫ z, proj f v.1.1 z from integral_prod_symm _ hi]
  unfold line
  erw [← integral_const_mul,← integral_sub hh hi.integral_prod_right]
  exact integral_congr_ae ((reflect_proj h hR hf).mono fun z he => by
    change proj f v.2.1 z = 2 * (proj R v.1.1 z * proj R f z) - proj f v.1.1 z
    rw [he,mul_assoc])

def extra (V R : Field) (u : Jet) : Line := fun z =>
  2 * proj R u.1 z * proj R (op V R) z - proj (op V R) u.1 z - 2 * speed (dy R) u z

lemma extra_eq (h : WeakZero c W R η v) (hR : Good R) (hn : ∀ z, proj R R z = 1)
    (hV : Moderate V) :
    extra V R v.1 =ᵐ[volume] proj (op V R) v.2.1 + (2:ℝ) • speed (dy R) v.2 := by
  filter_upwards [reflect_proj h hR (hR.operator hV),(reflect_speed h hR hn).2] with z he hs
  rw [extra,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,hs,Pi.neg_apply]
  ring

end Tangential.MovingTest

