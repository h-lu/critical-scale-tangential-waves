module
public import Proofs.GrowingSmooth.Continuous
public import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! From the paired distribution to an everywhere smooth scalar solution. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSmooth
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest Galerkin
open Laplacian
open scoped Distributions

variable {V R F φ : Field} {c : Cells} {η : ℝ} {u : Jet}

lemma lap_test (h : Reduced V R η u) (hF : Continuous F) (ha : u.1 =ᵐ[volume] F)
    (ht : Ends.Smooth φ) :
    (∫ p, lap φ p * F p) = ∫ p, φ p * (V p * F p - source V R η u p) := by
  have hv : Continuous V := ((h.potential 0).1 ()).continuous
  have h1 : Integrable (fun p => F p * (V p * φ p)) :=
    (hF.mul (hv.mul ht.reg.continuous)).integrable_of_hasCompactSupport ht.comp.mul_left.mul_left
  have h2 : Integrable (fun p => lap φ p * F p) :=
    ((ht.dx.dx.add ht.dy.dy).reg.continuous.mul hF).integrable_of_hasCompactSupport
      (ht.dx.dx.add ht.dy.dy).comp.mul_right
  have h3 : Integrable (fun p => source V R η u p * φ p) :=
    (h.smooth_source.continuous.mul ht.reg.continuous).integrable_of_hasCompactSupport ht.comp.mul_left
  have he := h.distribution ht.reg ht.comp
  have hh : (∫ p, F p * (V p * φ p)) - (∫ p, lap φ p * F p) =
      (∫ p, source V R η u p * φ p) := by
    rw [← integral_sub h1 h2]
    refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    simp only [op,Pi.sub_apply,Pi.mul_apply,hx]
    ring
  have hk : (∫ p, lap φ p * F p) =
      (∫ p, F p * (V p * φ p)) - (∫ p, source V R η u p * φ p) := by linarith only [hh]
  rw [hk,← integral_sub h1 h3]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma plane_test (h : Reduced V R η u) (hF : Continuous F) (ha : u.1 =ᵐ[volume] F)
    (φ : Galerkin.Test) :
    (∫ z, Δ (φ : ℂ → ℝ) z * onC F z) =
      ∫ z, φ z * (V (coord z)*onC F z - source V R η u (coord z)) := by
  let ψ : Field := φ ∘ coord.symm
  have ht : Ends.Smooth ψ := ⟨φ.contDiff.comp coord.symm.contDiff,
    φ.hasCompactSupport.comp_homeomorph coord.symm.toHomeomorph⟩
  have hh := lap_test h hF ha ht
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp',
    ← Complex.volume_preserving_equiv_real_prod.integral_comp'
      (fun p => ψ p * (V p*F p-source V R η u p))] at hh
  change (∫ z, onC (lap ψ) z * onC F z) =
    ∫ z, onC ψ z * (V (coord z)*onC F z - source V R η u (coord z)) at hh
  rw [← lap_onC (ht.reg.of_le (by simp)),
    show onC ψ = (φ : ℂ → ℝ) by ext z; exact congrArg φ (coord.symm_apply_apply z)] at hh
  exact hh

structure Realizes (V R : Field) (η : ℝ) (u : Jet) (F : Field) : Prop where
  smooth : ContDiff ℝ ∞ F
  val : u.1 =ᵐ[volume] F
  fst : u.2.1 =ᵐ[volume] dx F
  snd : u.2.2 =ᵐ[volume] dy F
  eq : lap F = V*F - source V R η u

theorem realize (hc : c.Lines) (h : Reduced V R η u) : ∃ F, Realizes V R η u F := by
  obtain ⟨F,hF,ha⟩ := continuous_rep hc h
  let G : ℂ × ℝ → ℝ := fun z => V (coord z.1)*z.2 - source V R η u (coord z.1)
  have hv : ContDiff ℝ ∞ V := (h.potential 0).1 ()
  have hG : ContDiff ℝ ∞ G := ((hv.comp (coord.contDiff.comp contDiff_fst)).mul contDiff_snd).sub
    (h.smooth_source.comp (coord.contDiff.comp contDiff_fst))
  have hk : Continuous (onC F) := hF.comp coord.continuous
  have ht := plane_test h hF ha
  have hr : ContDiffOn ℝ (((⊤ : ℕ∞) : ℕ∞ω)+1) (onC F) (⊤ : TopologicalSpace.Opens ℂ) :=
    TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp
      (k:=⊤) hG.contDiffOn hk.continuousOn ht
  have h1 : ContDiff ℝ ∞ (onC F) := by
    change ContDiffOn ℝ (∞+1) (onC F) univ at hr
    simpa [contDiffOn_univ] using hr
  have hs : ContDiff ℝ ∞ F := by simpa [onC,Function.comp_def] using h1.comp coord.symm.contDiff
  have hl := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    (hG.of_le (by simp)).contDiffOn hk.continuousOn ht
  rw [lap_onC (c2 hs)] at hl
  have hw := weak_jet_iff.mp (weak h.form)
  have hd := weak_jet_iff.mp (jet_weak (hs.of_le (by simp)))
  refine ⟨F,hs,ha,?_,?_,?_⟩
  · simpa [jet] using (hw.1.congr_ae (ae_restrict_of_ae ha)).ae_eq hd.1
  · simpa [jet] using (hw.2.congr_ae (ae_restrict_of_ae ha)).ae_eq hd.2
  ext p
  obtain ⟨z,rfl⟩ := coord.surjective p
  exact hl (mem_univ z)

end Tangential.GrowingSmooth

