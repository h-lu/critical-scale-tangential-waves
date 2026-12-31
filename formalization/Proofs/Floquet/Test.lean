module
public import Proofs.Floquet.Rotate
import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! Local distributional limits for rotated, nonperiodic real
coordinates. Compact tests absorb the gauge and the potential. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Set Filter MeasureTheory Laplacian Galerkin
open scoped Topology ContDiff Distributions
variable {F G : ℕ → Field} {f g V : Field} {T : ℝ}

structure LocalLimit (F : ℕ → Field) (f : Field) : Prop where
  continuous : Continuous f
  seq : ∀ n, Continuous (F n)
  test : ∀ {ψ : ℂ → ℝ}, Continuous ψ → HasCompactSupport ψ →
    Tendsto (fun n => ∫ x, ψ x * onC (F n) x) atTop (𝓝 (∫ x, ψ x * onC f x))

namespace LocalLimit
lemma of_mass (ht : 0 < T) (hm : InMass (some T) F f) (hp : Period f T) (hc : Continuous f)
    (h : ∀ n, Core T (F n)) : LocalLimit F f :=
  ⟨hc,fun n => (h n).smooth.continuous,
    fun {_} => in_chart hm ht (fun n => (h n).period) hp (fun n => (h n).smooth.continuous) hc⟩

lemma mul (hf : LocalLimit F f) (h : Continuous V) :
    LocalLimit (fun n => V*F n) (V*f) := by
  refine ⟨h.mul hf.continuous,fun n => h.mul (hf.seq n),fun {ψ} hψ hs => ?_⟩
  simpa only [onC,Function.comp_apply,Pi.mul_apply,mul_assoc] using
    hf.test (hψ.mul (h.comp coord.continuous)) hs.mul_right

lemma sub (hf : LocalLimit F f) (hg : LocalLimit G g) :
    LocalLimit (fun n => F n - G n) (f-g) := by
  refine ⟨hf.continuous.sub hg.continuous,fun n => (hf.seq n).sub (hg.seq n),fun {ψ} hψ hs => ?_⟩
  have he {u v : Field} (hu : Continuous u) (hv : Continuous v) :
      (∫ x, ψ x * onC (u-v) x) = (∫ x, ψ x * onC u x) - ∫ x, ψ x * onC v x := by
    simp only [onC,Function.comp_apply,Pi.sub_apply,mul_sub]
    exact integral_sub ((hψ.mul (hu.comp coord.continuous)).integrable_of_hasCompactSupport hs.mul_right)
      ((hψ.mul (hv.comp coord.continuous)).integrable_of_hasCompactSupport hs.mul_right)
  simp_rw [fun n => he (hf.seq n) (hg.seq n),he hf.continuous hg.continuous]
  exact (hf.test hψ hs).sub (hg.test hψ hs)

lemma rotate (hf : LocalLimit F f) (hg : LocalLimit G g) (k : ℝ) :
    LocalLimit (fun n => rot k (F n) (G n)) (rot k f g) :=
  (hf.mul (C_reg k).continuous).sub (hg.mul (S_reg k).continuous)

lemma poisson (hf : LocalLimit F f) (hv : ContDiff ℝ 1 V)
    (h : ∀ n, ContDiff ℝ 2 (F n)) (hl : LocalLimit (fun n => lap (F n)) (V*f)) :
    ContDiff ℝ 2 f ∧ ∀ x, lap f x = V x*f x := by
  let P : ℂ × ℝ → ℝ := fun p => V (coord p.1)*p.2
  have hP : ContDiff ℝ 1 P := (hv.comp (coord.contDiff.comp contDiff_fst)).mul contDiff_snd
  have he (φ : Test) : (∫ x, Δ (φ : ℂ → ℝ) x * onC f x) = ∫ x, φ x * P (x,onC f x) := by
    have h1 := hf.test (ψ := Δ (φ : ℂ → ℝ))
      (φ.contDiff.of_le (by simp : (2:ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).continuous_laplacian
      φ.hasCompactSupport.laplacian
    have eq (n) : (∫ x, Δ (φ : ℂ → ℝ) x * onC (F n) x) = ∫ x, φ x * onC (lap (F n)) x := by
      simpa only [smul_eq_mul,lap_onC (h n)] using
        (smooth_onC (h n)).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
          (μ:=volume) φ
    simp_rw [eq] at h1
    exact tendsto_nhds_unique h1 (hl.test φ.continuous φ.hasCompactSupport)
  have hc : Continuous (onC f) := hf.continuous.comp coord.continuous
  have h1 : ContDiffOn ℝ ((↑(1:ℕ∞) : ℕ∞ω)+1) (onC f) (⊤ : TopologicalSpace.Opens ℂ) :=
    TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp (k:=1)
      hP.contDiffOn hc.continuousOn he
  have h2 : ContDiff ℝ 2 (onC f) := by
    change ContDiffOn ℝ _ (onC f) univ at h1
    norm_num [contDiffOn_univ] at h1
    exact h1
  have h3 : ContDiff ℝ 2 f := by simpa [onC,Function.comp_def] using h2.comp coord.symm.contDiff
  have hu := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    hP.contDiffOn hc.continuousOn he
  rw [lap_onC h3] at hu
  refine ⟨h3,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := coord.surjective x
  exact hu (mem_univ z)

end LocalLimit
end Tangential.Floquet
