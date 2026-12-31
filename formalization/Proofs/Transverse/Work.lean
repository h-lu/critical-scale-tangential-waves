module
public import Proofs.Transverse.Divergence

/-! The transverse forcing contributes precisely one squared moving moment. -/
@[expose] public noncomputable section
namespace Tangential.Transverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux

variable {c : Cells} {R V U W f g F : Field} {η z : ℝ} {u : Jet} {p : Line}

def penalty (R f : Field) := ∫ z, proj (dy R) f z ^ 2

lemma proj_cut (g f : Field) (p : Line) : proj g (transverse p*f) = p*proj g f := by
  ext z
  simp only [proj,transverse,Pi.mul_apply,mul_assoc,integral_const_mul]

lemma Regular.slice (hf : Regular f) (z : ℝ) : MemLp (fun s => f (s,z)) 2 := by
  have hh := section_product hf.smooth hf.smooth hf.val hf.y hf.val hf.y
  refine (memLp_two_iff_integrable_sq
    (hf.smooth.continuous.comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable).mpr ?_
  simpa only [pow_two,Function.comp_apply] using hh.2 z

structure Solves (V R : Field) (η : ℝ) (f : Field) : Prop where
  reg : Regular f
  axis : Good R
  orth : ∀ z, proj R f z = 0
  moment : ContDiff ℝ ∞ (proj (dy R) f)
  eq : ∃ b : Line, ContDiff ℝ ∞ b ∧ ∀ x, op V f x =
    4*η^2*proj (dy R) f x.2*dy R x + b x.2*R x

theorem solves (h : Reduced V R η u) (k : Realizes V R η u F)
    (a : Translation V R U) (hz : bracket R U η u = 0) : Solves V R η (off R F) := by
  refine ⟨regular_off h k,h.axis,fun z => orth ((k.sections h).2 z) h.axis h.unit,?_,
    parallel V R u,parallel_smooth h,equation h k a hz⟩
  rw [funext (off_first h k)]
  exact (h.smooth h.axis.y).1

lemma Solves.load (h : Solves V R η f) (hp : compactLine p) : MemLp (transverse p*op V f) 2 := by
  obtain ⟨b,hb,he⟩ := h.eq
  have hr := mult_good h.axis.y (p:=fun z => 4*η^2*proj (dy R) f z)
    (contDiff_const.mul h.moment)
  have hs := mult_good h.axis hb
  exact cut_mem (show Good (op V f) from (funext he).symm ▸ hr.add hs).on_strips hp

lemma Solves.work (h : Solves V R η f) (hp : compactLine p) :
    MovingTest.pair (transverse p*f) (transverse p*op V f) =
      4*η^2 * penalty R (transverse p*f) := by
  have hi := (cut_mem h.reg.val hp).integrable_mul (h.load hp)
  obtain ⟨b,hb,he⟩ := h.eq
  refine (integral_prod_symm _ hi).trans ?_
  rw [penalty,proj_cut,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have ha := ((h.reg.slice z).integrable_mul (h.axis.y.slice z)).const_mul
    (p z^2 * (4*η^2 * proj (dy R) f z))
  have hc := ((h.reg.slice z).integrable_mul (h.axis.slice z)).const_mul (p z^2 * b z)
  refine Eq.trans ?_ ((integral_add ha hc).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [Pi.mul_apply,transverse,he]
    ring
  rw [integral_const_mul,integral_const_mul]
  change p z^2 * (4*η^2*proj (dy R) f z) * proj (dy R) f z +
    p z^2 * b z * proj R f z = 4*η^2 * (p z * proj (dy R) f z)^2
  rw [h.orth]
  ring

theorem Solves.energy (hc : c.Lines) (hw : PositiveCell c.upper W)
    (h : Solves (potential c W) R η f) (hp : compactLine p) :
    frozenQ c W (jet (transverse p*f)) =
      4*η^2 * penalty R (transverse p*f) + sqMass univ (transverse (deriv p)*f) := by
  rw [plane_E,localize h.reg hp (plane_int hc hw (h.reg.cut hp)) (h.load hp),h.work hp]

end Tangential.Transverse

