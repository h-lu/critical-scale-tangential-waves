module
public import Proofs.Conormal.Glue

import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends Laplacian
open scoped Distributions
variable {c : Cells} {W U F : Field} {v : Jet}

lemma plane_test (hv : CellForm none v) (he : Homogeneous univ U v) (hm : Matched U)
    (ha : v.1 =ᵐ[volume] F) (φ : Galerkin.Test) :
    (∫ z, Δ (φ : ℂ → ℝ) z * onC F z) =
      ∫ z, φ z * (2*U (coord z)*onC F z) := by
  let ψ : Field := φ ∘ coord.symm
  have ht : Smooth ψ := ⟨φ.contDiff.comp coord.symm.contDiff,
    φ.hasCompactSupport.comp_homeomorph coord.symm.toHomeomorph⟩
  have hh := lap_test hv he hm ha ht
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp',
    ← Complex.volume_preserving_equiv_real_prod.integral_comp' (fun p => ψ p * (2*U p*F p))] at hh
  change (∫ z, onC (lap ψ) z * onC F z) =
    ∫ z, onC ψ z * (2*U (coord z)*onC F z) at hh
  rw [← lap_onC (ht.reg.of_le (by simp)),
    show onC ψ = (φ : ℂ → ℝ) by ext z; exact congrArg φ (coord.symm_apply_apply z)] at hh
  exact hh

lemma plane_kernel (hc : c.Lines) (hw : PositiveCell c.upper W) (hv : CellForm none v)
    (he : Homogeneous univ (c.U W) v) :
    ∃ F, CellKernel none (c.U W) F ∧ v.1 =ᵐ[volume] F := by
  obtain ⟨F,hF,ha⟩ := continuous_rep hc hw hv he
  have hm := (hc.matched_iff _).mpr (.inr hw)
  let G : ℂ × ℝ → ℝ := fun z => 2*c.U W (coord z.1)*z.2
  have hG : ContDiff ℝ 1 G := by
    have hU : ContDiff ℝ 1 (c.U W) := hm.1.of_le (by decide)
    exact (contDiff_const.mul (hU.comp (coord.contDiff.comp contDiff_fst))).mul contDiff_snd
  have h := plane_test hv he hm ha
  have hk : Continuous (onC F) := hF.comp coord.continuous
  have h₁ : ContDiffOn ℝ ((↑(1:ℕ∞) : ℕ∞ω)+1) (onC F) (⊤ : TopologicalSpace.Opens ℂ) :=
    TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp (k:=1)
      hG.contDiffOn hk.continuousOn h
  have h₂ : ContDiff ℝ 2 (onC F) := by
    change ContDiffOn ℝ _ (onC F) univ at h₁
    norm_num [contDiffOn_univ] at h₁
    exact h₁
  have h₃ : ContDiff ℝ 2 F := by
    simpa [onC,Function.comp_def] using h₂.comp coord.symm.contDiff
  have hl := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    hG.contDiffOn hk.continuousOn h
  rw [lap_onC h₃] at hl
  refine ⟨F,⟨h₃,trivial,hv.l2.ae_eq (by rwa [region,Measure.restrict_univ]),?_⟩,ha⟩
  intro p
  obtain ⟨z,rfl⟩ := coord.surjective p
  exact neg_add_eq_zero.mpr (hl (mem_univ z))

end Tangential.Conormal
