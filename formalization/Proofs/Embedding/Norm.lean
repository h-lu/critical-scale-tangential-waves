module
public import Proofs.Kernel.Embedding

/-! The mass norm and its Hilbert space realization. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

abbrev massNorm (t : Option ℝ) := l2Norm (region t)
variable {t : Option ℝ} {f g : Field} {a : ℝ}

lemma massNorm_nonneg (t : Option ℝ) (f : Field) : 0 ≤ massNorm t f :=
  Real.sqrt_nonneg _

lemma massNorm_sq (t : Option ℝ) (f : Field) :
    massNorm t f ^ 2 = pair t f f := by
  rw [pair_self,massNorm,l2Norm,Real.sq_sqrt]
  exact integral_nonneg fun _ => sq_nonneg _

lemma massNorm_abs (t : Option ℝ) (f : Field) :
    massNorm t (fun x => |f x|) = massNorm t f := by
  simp only [massNorm,l2Norm,sqMass,sq_abs]

lemma massNorm_of_ae {x : HCell t} (hx : (x : Field) =ᵐ[volume.restrict (region t)] f) :
    massNorm t f = ‖x‖ := by
  rw [massNorm,l2Norm,← pair_self,← pair_of_ae hx hx,real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

lemma massNorm_lp (hf : L2Cell t f) : ‖hf.toLp f‖ = massNorm t f :=
  (massNorm_of_ae hf.coeFn_toLp).symm

lemma massNorm_dist (hf : L2Cell t f) (hg : L2Cell t g) :
    dist (hf.toLp f) (hg.toLp g) = massNorm t (f-g) := by
  rw [dist_eq_norm]
  exact (massNorm_of_ae ((Lp.coeFn_sub ..).trans (hf.coeFn_toLp.sub hg.coeFn_toLp))).symm

lemma massNorm_smul (a : ℝ) (hf : L2Cell t f) :
    massNorm t (a • f) = |a| * massNorm t f := by
  rw [← massNorm_lp (hf.const_smul a),MemLp.toLp_const_smul,norm_smul,Real.norm_eq_abs,massNorm_lp]
  exact hf

lemma massNorm_add (hf : L2Cell t f) (hg : L2Cell t g) :
    massNorm t (f+g) ≤ massNorm t f + massNorm t g := by
  rw [← massNorm_lp (hf.add hg),MemLp.toLp_add,← massNorm_lp hf,← massNorm_lp hg]
  exact norm_add_le ..

lemma massNorm_sub (hf : L2Cell t f) (hg : L2Cell t g) :
    massNorm t (f-g) ≤ massNorm t f + massNorm t g := by
  rw [← massNorm_dist hf hg,dist_eq_norm,← massNorm_lp hf,← massNorm_lp hg]
  exact norm_sub_le ..

lemma massNorm_zero {f : Field} (hf : L2Cell t f) (h : massNorm t f = 0) :
    f =ᵐ[volume.restrict (region t)] 0 := by
  rw [← massNorm_lp hf,norm_eq_zero] at h
  have he := hf.coeFn_toLp
  rw [h] at he
  exact he.symm.trans (Lp.coeFn_zero ..)

lemma pair_abs_le (hf : L2Cell t f) (hg : L2Cell t g) :
    |pair t f g| ≤ massNorm t f * massNorm t g := by
  rw [← pair_of_ae hf.coeFn_toLp hg.coeFn_toLp,← massNorm_lp hf,← massNorm_lp hg]
  exact abs_real_inner_le_norm ..

lemma StripTrace.mass_product (hf : L2Cell t f) (hg : L2Cell t g) :
    mass t (f*g) ≤ massNorm t f * massNorm t g := by
  have hf' : L2Cell t (fun x => |f x|) := hf.norm
  have hg' : L2Cell t (fun x => |g x|) := hg.norm
  have hh := (le_abs_self _).trans (pair_abs_le hf' hg')
  simpa only [massNorm_abs,mass,pair,Pi.mul_apply,abs_mul] using hh

lemma L2Cell.control (hf : L2Cell t f) (hg : Continuous g)
    (h : ∀ x, |g x| ≤ a * |f x|) : L2Cell t g :=
  (hf.const_mul a).mono hg.aestronglyMeasurable (Eventually.of_forall fun x => by
    simp only [Real.norm_eq_abs,abs_mul]
    exact (h x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))

lemma massNorm_mono (hf : L2Cell t f) (hg : L2Cell t g) (ha : 0 ≤ a)
    (h : ∀ᵐ x ∂volume.restrict (region t), |g x| ≤ a * |f x|) :
    massNorm t g ≤ a * massNorm t f := by
  have hh := massNorm_smul a hf
  rw [abs_of_nonneg ha] at hh
  rw [← hh]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae hg.integrable_sq (hf.const_smul a).integrable_sq
  filter_upwards [h] with x hx
  exact sq_le_sq.mpr (by simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha] using hx)

lemma massNorm_mul (hf : L2Cell t f) (hg : Continuous g)
    (h : ∀ x, |g x| ≤ a) : L2Cell t (g*f) ∧ massNorm t (g*f) ≤ a * massNorm t f := by
  have hb (x : Pt) : |(g*f) x| ≤ a * |f x| := by
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
  have hi : L2Cell t (g*f) := (hf.const_mul a).mono
    (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_mul]
      exact (hb x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))
  exact ⟨hi,massNorm_mono hf hi ((abs_nonneg _).trans (h 0)) (Eventually.of_forall hb)⟩

end Tangential

