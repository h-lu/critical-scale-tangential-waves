module
public import Proofs.Plane.Complex
public import Proofs.Plane.DeficitRates
import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-! Elliptic bootstrapping on the whole plane. -/
public noncomputable section
namespace Tangential
open MeasureTheory Set Laplacian
open scoped ContDiff Topology

lemma semilinear_smooth {f : Field} (hf : ContDiff ℝ 2 f) {F : ℂ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (h : ∀ z, lap f (coord z) = F (z,f (coord z))) :
    ContDiff ℝ ∞ f := by
  have hc := smooth_onC hf
  have hr : ContDiffOn ℝ (((⊤ : ℕ∞) : ℕ∞ω)+1) (onC f) (⊤ : TopologicalSpace.Opens ℂ) := by
    apply TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp
      (k := ⊤) hF.contDiffOn hc.continuous.continuousOn
    intro φ
    have he := hc.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
      (μ := volume) φ
    simp only [smul_eq_mul,lap_onC hf] at he
    refine he.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
    exact congrArg (fun v => φ z * v) (h z)
  have h1 : ContDiff ℝ ∞ (onC f) := by
    change ContDiffOn ℝ (∞+1) (onC f) univ at hr
    simpa [contDiffOn_univ] using hr
  have h2 := h1.comp coord.symm.contDiff
  simpa [onC,Function.comp_def] using h2

lemma DeficitPDE.smooth {V : Line} {W : Field} (h : DeficitPDE V W) (hV : IsUpper V) :
    ContDiff ℝ ∞ W := by
  let F : ℂ × ℝ → ℝ := fun p => (2*V p.1.re-p.2)*p.2
  have hc : ContDiff ℝ ∞ F := ((contDiff_const.mul
    (hV.smooth.comp (Complex.reCLM.contDiff.comp contDiff_fst))).sub contDiff_snd).mul contDiff_snd
  refine semilinear_smooth h.1 hc fun z => ?_
  change lap W (coord z) = (2*V (coord z).1 - W (coord z))*W (coord z)
  nlinarith [h.2 (coord z)]

lemma PositiveCell.smooth {V : Line} {W : Field} (h : PositiveCell V W) (hV : IsUpper V) :
    ContDiff ℝ ∞ W := h.1.smooth hV

theorem IsUpper.uniform_mixed {V : Line} (hV : IsUpper V)
    (B b : ℝ) (hB : 0 < B) (hb : 0 < b) (i j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ W, PositiveCell V W → Uniform univ W B →
      ∀ x, |mixed W i j x| ≤ C * Real.exp (-b * |x.1|) :=
  hV.uniform_mixed_of_smooth (fun _ h => h.smooth hV) B b hB hb i j

end Tangential

