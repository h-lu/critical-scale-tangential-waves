module
public import Proofs.Rectangle.Flux

/-! The localized identity holds for every admissible classical field
on a cylinder. Only f and its image need to be square integrable. -/
public noncomputable section
namespace Tangential.Rect
open Set Filter MeasureTheory Galerkin PeriodLaw Topology
variable {p V : Line} {f g U : Field} {d T : ℝ}

lemma loc_smooth (hp : compactLine p) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (localize p f) :=
  ((contDiff_line hp.1).of_le (by simp)).mul hf

lemma int_loc (hp : compactLine p) (hf : ContDiff ℝ 2 f) (hv : Continuous V) (hu : Continuous U)
    (d T : ℝ) : IntegrableOn (dens V U d (localize p f)) (region (some T)) := by
  have hz : ∀ x : Pt, x.1 ∉ tsupport p → localize p f x = 0 :=
    fun _ h => by simp [localize,liftLine,image_eq_zero_of_notMem_tsupport h]
  refine int_X (cont_dens hv hu (loc_smooth hp hf) d) hp (fun x hx => ?_) T
  rw [dens,hz x hx,dx0 hz x hx,dy0 hz x hx]
  ring

lemma integral_loc (hp : compactLine p) (hf : Domain V T f) (hv : Continuous V)
    (hu : Continuous U) (ht : 0 < T) (d : ℝ) :
    (∫ x in region (some T), dens V U d (localize p f) x) =
      ∫ x in region (some T), rhs p V U d f x := by
  have hx := flux_c hp hf.smooth (contDiff_dx hf.smooth (by decide))
  have hy := flux_c hp hf.smooth (contDiff_dy hf.smooth (by decide))
  have ix := int_X (contDiff_dx (m:=0) hx (by decide)).continuous hp
    (dx0 (flux_zero p f _)) T
  have iy := int_X (contDiff_dy (m:=0) hy (by decide)).continuous hp
    (dy0 (flux_zero p f _)) T
  have hX := region_dx_zero (hx.differentiable (by decide))
    (int_X hx.continuous hp (flux_zero p f _) T) ix
  have ht' : Period (liftLine p) T := rfl
  have hh : Period (flux p f (dy f)) T :=
    ht'.mul ((ht'.mul hf.period).mul (hf.period.dy (hf.smooth.differentiable (by decide))))
  have hY := region_dy_zero (t:=some T) (hy.differentiable (by decide)) ⟨ht,hh⟩
    (int_X hy.continuous hp (flux_zero p f _) T) iy
  have hi := int_loc hp hf.smooth hv hu d T
  rw [flux_eq hp hf.smooth] at hi ⊢
  have h₁ := hi.sub iy
  rw [add_sub_cancel_right] at h₁
  have h₂ := h₁.sub ix
  rw [add_sub_cancel_right] at h₂
  rw [integral_add' h₁ iy,integral_add' h₂ ix,hX,hY,add_zero,add_zero]

lemma sq_limit {w : ℕ → Line} {a : ℝ} (h : BoundedLimit w a) :
    BoundedLimit (fun i x => w i x ^ 2) (a^2) := by
  obtain ⟨C,hC⟩ := h.2.1
  exact ⟨fun i => (h.1 i).pow 2,⟨C^2,fun i x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC i x) 2⟩,
    fun x => (h.2.2 x).pow 2⟩

lemma int_mul {w : ℕ → Line} {a : ℝ} (h : BoundedLimit w a) (n : ℕ)
    (hf : IntegrableOn f (region (some T))) :
    IntegrableOn (fun x => f x * w n x.1) (region (some T)) := by
  obtain ⟨C,hC⟩ := h.2.1
  exact hf.mul_bdd ((h.1 n).comp continuous_fst).aestronglyMeasurable
    (c:=C) (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hC n x.1))

lemma rhs_limit (hf : Domain V T f) (hu : Continuous U) (hb : BoundedField U) (d : ℝ) :
    Tendsto (fun n => ∫ x in region (some T), rhs (cutoff n) V U d f x) atTop
      (𝓝 (pair (some T) f (linearized V U f)-d*N T f^2)) := by
  have hi := hf.mass.integrable_mul (hf.linear hu hb)
  have hj := hf.mass.integrable_sq
  have hs : IntegrableOn (src V U d f) (region (some T)) := hi.sub (hj.const_mul d)
  have hl := tensor_limit hs (sq_limit cutoff_lim) (BoundedLimit.const 1)
  have hr := tensor_limit hj (sq_limit cutoff_der_lim) (BoundedLimit.const 1)
  have h := hl.add hr
  simp only [tensor,mul_one,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h
  rw [N,massNorm_sq,pair_self,sqMass,pair,← integral_const_mul,← integral_sub (f:=fun x => f x*linearized V U f x) hi (hj.const_mul d)]
  refine h.congr (fun n => ?_)
  exact (integral_add (int_mul (sq_limit cutoff_lim) n hs)
    (int_mul (f:=fun x => f x^2) (sq_limit cutoff_der_lim) n hj)).symm

end Tangential.Rect
