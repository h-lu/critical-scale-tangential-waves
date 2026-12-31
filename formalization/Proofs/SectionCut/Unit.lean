module
public import Proofs.SectionCut.Coordinates
public import Waves.Physical

/-! Exact cancellation of the tube Jacobian in the weighted section pairing. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

variable {g : Geometry} {h : ℝ} {f : Field}

lemma inside (v : Valid g h) {s : ℝ} (hs : |√h*s| ≤ 1) : |h*s| < g.r₀ := by
  have hp := sqrt_pos.mpr v.pos
  rw [show h*s = √h*(√h*s) by rw [← mul_assoc,← sq,Real.sq_sqrt v.pos.le],
    abs_mul,abs_of_pos hp]
  exact (mul_le_of_le_one_right hp.le hs).trans_lt (by linarith [v.radius])

lemma pair (v : Valid g h) (hl : ∀ z, 1/2 ≤ size (cut h f) z) (y : ℝ) :
    let r := physical h (finish g h f)
    g.sectionPair h r r y = 1 := by
  intro r
  let u := unitize (cut h f)
  have hm : MeasurableSet {s : ℝ | |h*s| < g.r₀} := by measurability
  rw [Geometry.sectionPair,← integral_indicator hm]
  refine Eq.trans ?_ (unitize_unit _ _ (hl (y/h)))
  rw [proj]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : |√h*s| ≤ 1
  · rw [indicator_of_mem (show s ∈ {s : ℝ | |h*s| < g.r₀} from inside v hs)]
    have he := v.factor (p:=(s,y/h)) hs
    rw [mul_div_cancel₀ _ v.pos.ne'] at he
    have hp : 0 < jac g h (s,y/h) := by
      rw [jac,sqrt_pos]
      linarith [(abs_le.mp (v.small (s,y/h))).1]
    change (jac g h (s,y/h)*u (s,y/h)) * (jac g h (s,y/h)*u (s,y/h)) /
      (1+g.curvature y*h*s) = u (s,y/h)*u (s,y/h)
    rw [← he,mul_mul_mul_comm,← sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne')]
  have hh : cut h f (s,y/h) = 0 :=
    (cut_off (p:=(s,y/h)) f (not_le.mp hs)).eq_of_nhds
  by_cases ht : |h*s| < g.r₀
  · rw [indicator_of_mem (show s ∈ {s : ℝ | |h*s| < g.r₀} from ht)]
    simp only [r,physical,finish,Pi.mul_apply,unitize,hh,mul_zero,zero_div]
  rw [indicator_of_notMem (show s ∉ {s : ℝ | |h*s| < g.r₀} from ht)]
  simp only [unitize,hh,mul_zero]

lemma unit (hg : g.Admissible) (v : Valid g h) (hl : ∀ z, 1/2 ≤ size (cut h f) z)
    (hf : Period f (g.ell/h)) (hd : ContDiff ℝ ∞ (finish g h f)) :
    g.UnitSection h (physical h (finish g h f)) :=
  ⟨v.radius,physical_smooth hd _,physical_support g v.pos _,
    physical_period (finish_period hg v.pos hf),pair v hl⟩

end Tangential.SectionCut
