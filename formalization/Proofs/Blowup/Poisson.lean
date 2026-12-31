module
public import Proofs.Blowup.Extract

import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Laplacian
open scoped Distributions
variable {F : ℕ → Field} {u : Field} {ψ : ℂ → ℝ}

lemma test_limit (hb : Limited F) (hc : ∀ n, Continuous (F n))
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (u x)))
    (h : Continuous ψ) (k : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ x, ψ x * onC (F n) x) atTop (𝓝 (∫ x, ψ x * onC u x)) := by
  obtain ⟨B,_,he⟩ := hb _ (k.isCompact.image Tangential.coord.continuous)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => |ψ z| * B)
    (Eventually.of_forall fun n =>
      (h.mul ((hc n).comp Tangential.coord.continuous)).aestronglyMeasurable) ?_
    ((h.integrable_of_hasCompactSupport k).abs.mul_const _)
    (Eventually.of_forall fun z => (ht (Tangential.coord z)).const_mul _)
  filter_upwards [he] with n hn
  filter_upwards with x
  by_cases hx : x ∈ tsupport ψ
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hn _ (mem_image_of_mem _ hx)) (abs_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem elliptic_limit (hs : ∀ n, ContDiff ℝ 2 (F n))
    (hb : Limited F) (hk : Limited (fun n => lap (F n)))
    (hc : Continuous u) (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (u x)))
    {G : Pt × ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (he : ∀ x, Tendsto (fun n => lap (F n) x) atTop (𝓝 (G (x,u x)))) :
    ContDiff ℝ 2 u ∧ ∀ x, lap u x = G (x,u x) := by
  let A : ℂ × ℝ → ℝ := fun z => G (Tangential.coord z.1,z.2)
  have hA : ContDiff ℝ 1 A := (hG.comp
    ((Tangential.coord.contDiff.comp contDiff_fst).prodMk contDiff_snd)).of_le (by simp)
  have hC : Continuous (onC u) := hc.comp Tangential.coord.continuous
  have hw (φ : Galerkin.Test) :
      (∫ x, Δ (φ : ℂ → ℝ) x * onC u x) = ∫ x, φ x * A (x,onC u x) := by
    have h₁ := test_limit hb (fun n => (hs n).continuous) ht (ψ:=Δ (φ : ℂ → ℝ))
      (φ.contDiff.of_le (by simp : (2:ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).continuous_laplacian
      φ.hasCompactSupport.laplacian
    have h₂ := test_limit hk (fun n => cont_lap (hs n)) he φ.continuous φ.hasCompactSupport
    have hl (n : ℕ) : (∫ x, Δ (φ : ℂ → ℝ) x * onC (F n) x) =
        ∫ x, φ x * onC (lap (F n)) x := by
      simpa only [smul_eq_mul,lap_onC (hs n)] using (smooth_onC (hs n)).contDiffOn
        |>.integral_laplacian_smul_eq_integral_smul_laplacian (μ:=volume) φ
    exact tendsto_nhds_unique (h₁.congr hl) h₂
  have hu := TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp
    (k:=1) hA.contDiffOn hC.continuousOn hw
  have h2 : ContDiff ℝ 2 (onC u) := by
    change ContDiffOn ℝ _ (onC u) univ at hu
    norm_num [contDiffOn_univ] at hu
    exact hu
  have h3 : ContDiff ℝ 2 u := by simpa [onC,Function.comp_def] using h2.comp Tangential.coord.symm.contDiff
  have hh := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    hA.contDiffOn hC.continuousOn hw
  rw [lap_onC h3] at hh
  exact ⟨h3,fun x => by obtain ⟨z,rfl⟩ := Tangential.coord.surjective x;exact hh (mem_univ z)⟩

end Tangential.Wall.Blowup
