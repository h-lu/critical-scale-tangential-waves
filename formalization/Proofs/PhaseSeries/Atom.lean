module
public import Proofs.PhaseSeries.Cut

/-! The derivative cost of a cutoff monomial from a single rescaling on the product space. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSeries
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f : E → ℝ} {x : E} {ζ : Line}
  {i j k m n : ℕ} {δ a C r R : ℝ}

def model (ζ : Line) (f : E → ℝ) (j : ℕ) (z : ℝ × E) :=
  ζ z.1 * z.1^j * f z.2

def atom (ζ : Line) (δ : ℝ) (f : E → ℝ) (j : ℕ) (z : ℝ × E) :=
  ζ (z.1 / δ) * z.1^j * f z.2

lemma model_smooth (h : Cutoff ζ r R) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (model ζ f j) :=
  ((pulse_smooth h j).comp contDiff_fst).mul (hf.comp contDiff_snd)

lemma atom_smooth (h : Cutoff ζ r R) (hf : ContDiff ℝ ∞ f) (δ : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (atom ζ δ f j) :=
  ((h.1.comp (contDiff_fst.div_const _)).mul (contDiff_fst.pow _)).mul (hf.comp contDiff_snd)

omit [NormedSpace ℝ E] in
lemma model_support (h : Cutoff ζ r R) (hc : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (model ζ f j) := by
  refine (HasCompactSupport.intro ((compact_support h).isCompact.prod hc.isCompact) ?_)
  intro z hz
  by_cases ht : z.1 ∈ tsupport ζ
  · rw [model,image_eq_zero_of_notMem_tsupport (fun hf => hz ⟨ht,hf⟩),mul_zero]
  rw [model,image_eq_zero_of_notMem_tsupport ht,zero_mul,zero_mul]

def zoom (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ) :
    ℝ × E →L[ℝ] ℝ × E :=
  (δ⁻¹ • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

lemma zoom_bound (hδ : 0 < δ) (hd : δ ≤ 1) : ‖zoom E δ‖ ≤ δ⁻¹ := by
  refine (zoom E δ).opNorm_le_bound (by positivity) fun z => ?_
  change max ‖δ⁻¹*z.1‖ ‖z.2‖ ≤ δ⁻¹ * max ‖z.1‖ ‖z.2‖
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  exact max_le (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
    ((le_max_right ..).trans (le_mul_of_one_le_left (by positivity)
      (one_le_inv₀ hδ |>.mpr hd)))

lemma atom_eq (ζ : Line) (hδ : 0 < δ) (f : E → ℝ) (j : ℕ) :
    atom ζ δ f j = δ^j • (model ζ f j ∘ zoom E δ) := by
  funext z
  change ζ (z.1/δ)*z.1^j*f z.2 = δ^j * (ζ (δ⁻¹*z.1)*(δ⁻¹*z.1)^j*f z.2)
  rw [div_eq_inv_mul,mul_pow,inv_pow]
  field_simp

lemma scaled (h : Cutoff ζ r R) (hf : ContDiff ℝ ∞ f) (hδ : 0 < δ) (hd : δ ≤ 1)
    (j k : ℕ) (z : ℝ × E) :
    ‖iteratedFDeriv ℝ k (atom ζ δ f j) z‖ ≤
      δ^j * (‖iteratedFDeriv ℝ k (model ζ f j) (zoom E δ z)‖ * (δ⁻¹)^k) := by
  have hm := model_smooth h hf j
  have hs := (hm.comp (zoom E δ).contDiff).contDiffAt (x:=z)
  rw [atom_eq ζ hδ,iteratedFDeriv_const_smul_apply (hs.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (pow_nonneg hδ.le _),(zoom E δ).iteratedFDeriv_comp_right hm z (by simp)]
  refine mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    _ _).trans ?_) (by positivity)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (zoom_bound hδ hd) _)
    (norm_nonneg _)

end Tangential.PhaseSeries
