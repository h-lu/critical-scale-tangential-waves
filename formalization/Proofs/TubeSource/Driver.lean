module
public import Proofs.TubeSource.Push

/-! The smooth finite-rank forcing term on the original Neumann domain. -/
@[expose] public noncomputable section
namespace Tangential.TubeSource
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

def extra (g : Geometry) (h : ℝ) (R V f : Field) :=
  push g h (liftLine (adj g h R V f) * R)

def driver (g : Geometry) (h : ℝ) (R V : Field) (η : ℝ) (f : Field) : Field :=
  (1-η) • (TubeLap.op h V (part g h R f) - extra g h R V f)

variable (b : TubeWeak.State g h R V η w)
include b

lemma extra_test : testOn g.Ω (extra g h R V w.1.1) :=
  push_test b.setup ((adj_reg b).test (TubeLap.base b.setup))

lemma eq_extra (hf : L g.Ω f) (hs : ContDiffOn ℝ ∞ f g.Ω) :
    TubeWeak.eval g h V w.2.1 (component g h R f) =
      ∫ x in g.Ω, f x * extra g h R V w.1.1 x :=
  (test_second b (TubeMoment.projected b.setup hs)).trans
    (pairing_scalar b.setup (adj_reg b) hf).symm

lemma smooth (hv : ContDiffOn ℝ ∞ V g.closed) :
    ContDiffOn ℝ ∞ (driver g h R V η w.1.1) g.closed := by
  have hp := (part_test b).1
  have hl : ContDiff ℝ ∞ (lap (part g h R w.1.1)) :=
    (dx_smooth (dx_smooth hp)).add (dy_smooth (dy_smooth hp))
  exact (((contDiffOn_const.mul hl.contDiffOn).add (hv.mul hp.contDiffOn)).sub
    (extra_test b).1.contDiffOn).const_smul (1-η)

lemma eval_driver (S : Wall.System g h u) (he : V = pot g h u a)
    (hf : L g.Ω f) (hs : ContDiffOn ℝ ∞ f g.Ω) :
    (∫ x in g.Ω, f x * driver g h R V η w.1.1 x) =
      (1-η) * (TubeWeak.eval g h V f (part g h R w.1.1) -
        TubeWeak.eval g h V w.2.1 (component g h R f)) := by
  have hi : Integrable (fun x => f x * TubeLap.op h V (part g h R w.1.1) x) (μ g.Ω) := by
    rw [he]
    exact hf.integrable_mul (op_l2 S (part_test b) _)
  have hj : Integrable (fun x => f x * extra g h R V w.1.1 x) (μ g.Ω) :=
    hf.integrable_mul (testL ⟨_,extra_test b⟩)
  rw [eq_extra b hf hs,TubeWeak.eval,← integral_sub hi hj,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [driver,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    ring)

lemma read {p : Pt} (hp : p ∈ cover g h) :
    factor g h p ^ 2 * driver g h R V η w.1.1 (chart g h p) =
      (1-η) * (TubeLap.D g h V (liftLine (moment g h w.1.1 R) * R) p -
        adj g h R V w.1.1 p.1 * R p) := by
  have he := TubeLap.read b.setup.geo hp (part_test b).1
    (f:=liftLine (moment g h w.1.1 R) * R) (fun _ hq => (common_profile b).pull b.setup hq) V
  have hx := (factor_pos b.setup.geo hp).ne'
  rw [he,driver,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,extra,
    push_eq b.setup ((adj_reg b).test (TubeLap.base b.setup)) hp,Pi.mul_apply,liftLine]
  field_simp

end Tangential.TubeSource
