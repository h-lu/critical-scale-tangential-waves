module
public import Proofs.WaveJoint.Derivative
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! Differentiation under the compactly supported weak derivative identities. -/
@[expose] public noncomputable section
namespace Tangential.WaveJoint
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

open WaveShift WaveParam WaveResidual
variable {Y₀ Y₁ Y₂ : ℝ → Field} {U Q : ℝ → SupField} {j₀ m : ℕ}

lemma Phase.loc (h : Phase O n Y₀) (hO : IsOpen O) (t : ℝ) :
    LocallyIntegrableOn (Y₀ t) (side O) :=
  ((h.cont t).mono (side_sub O)).locallyIntegrableOn (side_open hO).measurableSet

lemma Phase.integrable (h : Phase O n Y₀) (hO : IsOpen O)
    (hf : testOn (side O) f) (t : ℝ) :
    IntegrableOn (fun p => Y₀ t p * f p) (side O) := by
  have hi := (h.loc hO t).integrable_smul_left_of_hasCompactSupport
    hf.1.continuous hf.2.1 hf.2.2
  simpa only [smul_eq_mul,mul_comm] using hi.integrableOn (s:=side O)

lemma Phase.test_deriv (h : Phase O n Y₀) (hO : IsOpen O)
    (hf : testOn (side O) f) (t : ℝ) :
    HasDerivAt (fun s => ∫ p in side O, Y₀ s p * f p)
      (∫ p in side O, phaseDeriv Y₀ t p * f p) t := by
  have hk := (isCompact_Icc (a:=t-1) (b:=t+1)).prod hf.2.1.isCompact
  have hm : Icc (t-1) (t+1) ×ˢ tsupport f ⊆ box O :=
    Set.prod_mono (subset_univ _) (hf.2.2.trans (side_sub O))
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (h.next.base.continuousOn.mono hm)
  have hi : IntegrableOn f (side O) := (hf.1.continuous.integrable_of_hasCompactSupport
    hf.2.1).integrableOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s p => Y₀ s p * f p) (F':=fun s p => phaseDeriv Y₀ s p * f p)
    (bound:=fun p => B*‖f p‖)
    (Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith))
    (Eventually.of_forall fun s => (h.integrable hO hf s).aestronglyMeasurable)
    (h.integrable hO hf t) (h.next.integrable hO hf t).aestronglyMeasurable
    (Eventually.of_forall fun p s hs => by
      by_cases hp : p ∈ tsupport f
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB (s,p) ⟨hs,hp⟩) (norm_nonneg _)
      simp [image_eq_zero_of_notMem_tsupport hp]) (hi.norm.const_mul B)
    ((ae_restrict_mem (side_open hO).measurableSet).mono fun p hp s _ =>
      (h.deriv (side_sub O hp) s).mul_const _)).2

lemma test_gradient (hf : testOn S f) (p : Pt) :
    testOn S (fun z => fderiv ℝ f z p) := by
  have hs : tsupport (fun z => fderiv ℝ f z p) ⊆ tsupport f :=
    (closure_mono (show Function.support (fun z => fderiv ℝ f z p) ⊆
      Function.support (fderiv ℝ f) from fun _ hz he => hz (by simp only [he,zero_apply]))).trans
        (tsupport_fderiv_subset ℝ)
  exact ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hf.2.1.mono' ((subset_tsupport _).trans hs),hs.trans hf.2.2⟩

lemma weak_phase (hO : IsOpen O) (h : Phase O n Y₀) (k : Phase O n Y₁)
    (hw : ∀ s, W (side_open hO) z (Y₀ s) (Y₁ s)) :
    ∀ s, W (side_open hO) z (phaseDeriv Y₀ s) (phaseDeriv Y₁ s) := by
  intro s
  apply (w_iff _ (h.next.loc hO s) (k.next.loc hO s)).mpr
  intro φ hφ
  have he : (fun t => ∫ p in side O, Y₁ t p * φ p) =
      (fun t => -(∫ p in side O, Y₀ t p * fderiv ℝ φ p z)) :=
    funext fun t => (w_iff (side_open hO) (h.loc hO t) (k.loc hO t)).mp (hw t) _ hφ
  have hd := k.test_deriv hO hφ s
  rw [he] at hd
  exact hd.unique (h.test_deriv hO (test_gradient hφ z) s).neg

end Tangential.WaveJoint
