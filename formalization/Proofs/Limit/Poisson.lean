module
public import Proofs.Limit.Test
import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! Passing to the elliptic equation in both physical variables via
arbitrary compact tests. The complex plane is only a Euclidean chart. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin
open Set Filter MeasureTheory Laplacian
open scoped ContDiff Topology Distributions
variable {F : ℕ → Field} {f g : Field} {V : Line} {T : ℝ} {ψ : ℂ → ℝ}

abbrev Test := TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤

lemma in_chart (h : InMass (some T) F f) (ht : 0 < T)
    (hp : ∀ n, Period (F n) T) (hp' : Period f T)
    (hc : ∀ n, Continuous (F n)) (hc' : Continuous f)
    (hg : Continuous ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ x, ψ x * onC (F n) x) atTop (𝓝 (∫ x, ψ x * onC f x)) := by
  have he (u : Field) : (∫ x, u x * (ψ ∘ coord.symm) x) = ∫ x, ψ x * onC u x := by
    rw [← Complex.volume_preserving_equiv_real_prod.integral_comp' (fun x => u x*(ψ ∘ coord.symm) x)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change u (coord x)*ψ (coord.symm (coord x)) = ψ x*u (coord x)
    rw [coord.symm_apply_apply,mul_comm]
  simp_rw [← he]
  exact h.test ht hp hp' hc hc' (hg.comp coord.symm.continuous)
    (hs.comp_homeomorph coord.symm.toHomeomorph)

def pot (V : Line) (φ : ℂ → ℝ) : ℂ → ℝ := fun x => 2*V (coord x).1*φ x
lemma pot_cont (h : Continuous V) (k : Continuous ψ) : Continuous (pot V ψ) :=
  (continuous_const.mul (h.comp (continuous_fst.comp coord.continuous))).mul k
lemma pot_supp (V : Line) (k : HasCompactSupport ψ) : HasCompactSupport (pot V ψ) :=
  k.mul_left

lemma collect (hV : Continuous V) (hf : Continuous f) (hg : Continuous g) (φ : Test) :
    (∫ x, pot V φ x * onC f x) - (∫ x, φ x * onC g x) =
    ∫ x, φ x * (2*V (coord x).1 * onC f x - onC g x) := by
  have hi : Integrable (fun x => pot V φ x * onC f x) := ((pot_cont hV φ.continuous).mul (hf.comp coord.continuous)).integrable_of_hasCompactSupport
    (μ := volume) (pot_supp V φ.hasCompactSupport).mul_right
  have hj : Integrable (fun x => φ x * onC g x) := (φ.continuous.mul (hg.comp coord.continuous)).integrable_of_hasCompactSupport
    (μ := volume) φ.hasCompactSupport.mul_right
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with x
  unfold pot onC; ring

lemma equation_test (hf : ContDiff ℝ 2 f) (hv : Continuous V) (φ : Test) :
    (∫ x, Δ (φ : ℂ → ℝ) x * onC f x) =
      (∫ x, pot V φ x * onC f x) - ∫ x, φ x * onC (A V f) x := by
  have he := (smooth_onC hf).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
    (μ := volume) φ
  have ha : Continuous (A V f) := (cont_lap hf).neg.add
    (continuous_const.smul ((hv.comp continuous_fst).mul hf.continuous))
  rw [collect hv hf.continuous ha φ]
  simp only [smul_eq_mul,lap_onC hf] at he
  refine he.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [onC,Function.comp_apply,A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
    Pi.mul_apply,liftLine]; ring

theorem poisson_limit (hV : ContDiff ℝ ∞ V) (hr : ∀ n, Regular V T (F n))
    (hm : InMass (some T) F f) (hg : InMass (some T) (fun n => A V (F n)) g)
    (hf : Continuous f) (hp : Period f T) (hgc : Continuous g) (hgp : Period g T)
    {G : ℂ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (h : ∀ z, 2*V (coord z).1*f (coord z) - g (coord z) = G (z,f (coord z))) :
    ContDiff ℝ 2 f ∧ A V f = g := by
  have ht : 0 < T := (hr 0).base.allow.1
  have he (φ : Test) : (∫ x, Δ (φ : ℂ → ℝ) x * onC f x) = ∫ x, φ x * G (x,onC f x) := by
    have hs {ψ : ℂ → ℝ} := in_chart (ψ := ψ) hm ht (fun n => (hr n).base.allow.2) hp
      (fun n => (hr n).smooth.continuous) hf
    have h1 := hs (ψ := Δ (φ : ℂ → ℝ))
      (φ.contDiff.of_le (by simp : (2:ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).continuous_laplacian
      φ.hasCompactSupport.laplacian
    have h2 := hs (pot_cont hV.continuous φ.continuous) (pot_supp _ φ.hasCompactSupport)
    have h3 := in_chart hg ht (fun n => (hr n).rhs.pair.1.val.2) hgp
      (fun n => ((hr n).diff_A hV).continuous) hgc φ.continuous φ.hasCompactSupport
    simp_rw [fun n => equation_test (hr n).base.smooth hV.continuous φ] at h1
    refine (tendsto_nhds_unique h1 (h2.sub h3)).trans ((collect hV.continuous hf hgc φ).trans ?_)
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg (φ x * ·) (h x))
  have hc : Continuous (onC f) := hf.comp coord.continuous
  have h1 : ContDiffOn ℝ ((↑(1:ℕ∞) : ℕ∞ω)+1) (onC f) (⊤ : TopologicalSpace.Opens ℂ) :=
    TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp (k := 1)
      hG.contDiffOn hc.continuousOn he
  have h2 : ContDiff ℝ 2 (onC f) := by
    change ContDiffOn ℝ _ (onC f) univ at h1
    norm_num [contDiffOn_univ] at h1
    exact h1
  have h3 : ContDiff ℝ 2 f := by
    simpa [onC,Function.comp_def] using h2.comp coord.symm.contDiff
  have hl := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    hG.contDiffOn hc.continuousOn he
  rw [lap_onC h3] at hl
  refine ⟨h3,?_⟩
  ext p
  obtain ⟨z,rfl⟩ := coord.surjective p
  have hi : lap f (coord z) = G (z,f (coord z)) := hl (mem_univ z)
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine]
  linarith only [hi,h z]

end Tangential.Galerkin

