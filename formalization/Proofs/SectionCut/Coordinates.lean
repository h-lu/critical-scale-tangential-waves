module
public import Proofs.SectionCut.Finish

/-! Return from the fast tangential coordinate to the arclength cover in the order used by Sections. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

variable {h : ℝ} {f : Field}

def physical (h : ℝ) (f : Field) : Field := fun p => f (p.2,p.1/h)

lemma physical_smooth (hf : ContDiff ℝ ∞ f) (h : ℝ) : ContDiff ℝ ∞ (physical h f) :=
  hf.comp (contDiff_snd.prodMk (contDiff_fst.div_const h))

lemma physical_mixed (hf : ContDiff ℝ ∞ f) (hh : 0 < h) (i j : ℕ) (y s : ℝ) :
    h^i * |mixed (physical h f) i j (y,s)| = |mixed f j i (s,y/h)| := by
  have hd : ContDiff ℝ ∞ (dx^[j] f) := by
    induction j with
    | zero => exact hf
    | succ j ih => rw [Function.iterate_succ_apply']; exact dx_smooth ih
  have hx : ContDiff ℝ i (fun z => dx^[j] f (s,z)) :=
    (contDiff_infty.mp hd i).comp (contDiff_const.prodMk contDiff_id)
  have he (x : ℝ) :
      iteratedDeriv j (fun t => physical h f (x,t)) s = dx^[j] f (s,h⁻¹*x) := by
    rw [iter_x]
    simp only [physical,div_eq_inv_mul]
  have hy := congrFun (iteratedDeriv_comp_const_mul hx h⁻¹) y
  conv_lhs => simp only [mixed,he]
  rw [hy,abs_mul,abs_of_pos (pow_pos (inv_pos.mpr hh) _),inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ hh.ne')]
  conv_rhs => rw [derivatives_commute hf,iter_y,div_eq_inv_mul]

lemma physical_period {T : ℝ} (hf : Period f (T/h)) (y s : ℝ) :
    physical h f (y+T,s) = physical h f (y,s) := by
  rw [physical,physical,add_div]
  exact hf.fiber s _

lemma physical_window (hh : 0 < h) (f : Field) (y : ℝ) :
    (fun x : Pt => physical h f (y+h*x.2,x.1)) = shift f (y/h) := by
  funext p
  simp only [physical,shift,add_div,mul_div_cancel_left₀ _ hh.ne',add_comm (y/h)]

lemma physical_support (g : Geometry) (hh : 0 < h) (f : Field) :
    tsupport (physical h (finish g h f)) ⊆ {z | |z.2| < 2 / √h} := by
  intro z hz
  by_contra hn
  have hp : 1 < |√h*z.2| := by
    change ¬ |z.2| < 2 / √h at hn
    have he := (div_le_iff₀ (sqrt_pos.mpr hh)).mp (not_lt.mp hn)
    rw [abs_mul,abs_of_pos (sqrt_pos.mpr hh),mul_comm]
    exact lt_of_lt_of_le (by norm_num) he
  have hc : Continuous (fun p : Pt => (p.2,p.1/h)) := continuous_snd.prodMk
    (continuous_fst.div_const _)
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    ((hc.tendsto z).eventually (finish_off (p:=(z.2,z.1/h)) g f hp))) hz

end Tangential.SectionCut
