module
public import Proofs.Direction.Pulse

/-! Exact coordinate and length rescaling to the deformation variables. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


def rescaled (c : Cells) (R : Field) := √c.unitScale • dilate R c.unitScale

def Exponential (R : Field) :=
  ∀ i j : ℕ, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ x, |mixed R i j x| ≤ C * exp (-a * |x.1|)

variable {R : Field} {c : Cells}

lemma mixed_dilate (hf : ContDiff ℝ ∞ R) (r : ℝ) (i j : ℕ) :
    mixed (dilate R r) i j = r^(i+j) • dilate (mixed R i j) r := by
  induction j generalizing R with
  | zero =>
    simp only [Nat.add_zero,mixed_eq,Function.iterate_zero_apply]
    induction i generalizing R with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply,dx_dilate (hf.differentiable (by simp)),pow_succ',
        Function.iterate_succ_apply _ i R]
      have he := mixed_smul r (dilate (dx R) r) i 0
      simp only [mixed_eq,Function.iterate_zero_apply] at he
      rw [he,ih (dx_smooth hf),smul_smul]
  | succ j ih =>
    have he (g : Field) : mixed g i (j+1) = mixed (dy g) i j := by
      rw [mixed_eq,Function.iterate_succ_apply _ j g,mixed_eq]
    rw [he,he,dy_dilate (hf.differentiable (by simp)),mixed_smul,
      ih (dy_smooth hf),smul_smul,Nat.add_succ,pow_succ']

lemma rescaled_decay (hc : c.Lines) (hf : ContDiff ℝ ∞ R) (hd : DecayOn univ R) :
    Exponential (rescaled c R) := by
  intro i j
  obtain ⟨C,hC,b⟩ := hd i j
  have hu := hc.unitScale_pos
  refine ⟨c.unitScale,√c.unitScale * (c.unitScale^(i+j) * C),hu,by positivity,fun x => ?_⟩
  have h := b (c.unitScale*x.1) (c.unitScale*x.2) (mem_univ _)
  rw [abs_mul,abs_of_pos hu,show (-1:ℝ) * (c.unitScale * |x.1|) =
    -c.unitScale * |x.1| by ring] at h
  simp only [rescaled,mixed_smul,mixed_dilate hf,Pi.smul_apply,smul_eq_mul,dilate,abs_mul,
    abs_of_pos (sqrt_pos.mpr hu),abs_of_pos (pow_pos hu (i+j)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

lemma rescaled_unit (hc : c.Lines) (hu : ∀ z, proj R R z = 1) (z : ℝ) :
    proj (rescaled c R) (rescaled c R) z = 1 := by
  let g := fun s => R (s,c.unitScale*z) * R (s,c.unitScale*z)
  have he (s) : rescaled c R (s,z) * rescaled c R (s,z) = c.unitScale * g (c.unitScale*s) := by
    simp only [rescaled,Pi.smul_apply,smul_eq_mul,dilate,g]
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hc.unitScale_pos.le]
  have hj := Measure.integral_comp_mul_left g c.unitScale
  have hg : (∫ s, g s) = 1 := hu _
  simp only [proj,he,integral_const_mul,hj,hg]
  simp [abs_of_pos hc.unitScale_pos,hc.unitScale_pos.ne']

lemma rescaled_pos (hc : c.Lines) (hp : ∀ p, 0 < R p) (p : Pt) : 0 < rescaled c R p :=
  mul_pos (Real.sqrt_pos.mpr hc.unitScale_pos) (hp _)

lemma rescaled_smooth (hc : ContDiff ℝ ∞ R) (c : Cells) :
    ContDiff ℝ ∞ (rescaled c R) := (smooth_dilate hc _).const_smul (√c.unitScale)


lemma frame_rescaled {W : Field} (hc : c.Lines) (hf : ContDiff ℝ ∞ W)
    (h : Frame (dy W) R) : Frame (dy (c.normalized W)) (rescaled c R) := by
  refine ⟨rescaled_pos hc h.pos,rescaled_unit hc h.unit,fun z => ?_⟩
  have hv := hc.v₀_pos
  have hu := hc.unitScale_pos
  have hs := Real.sqrt_pos.mpr hu
  obtain ⟨a,ha,hb⟩ := h.aligned (c.unitScale*z)
  unfold Aligned
  rw [Cells.normalize_eq,dy_smul,dy_dilate (hf.differentiable (by simp)),dy_smul,dy_smul,
    dy_dilate ((dy_smooth hf).differentiable (by simp))]
  refine ⟨c.v₀⁻¹ * c.unitScale * a / √c.unitScale,fun s => ?_,fun he => ?_⟩
  · simp only [rescaled,Pi.smul_apply,smul_eq_mul,dilate,ha]
    field_simp
  · have h0 : a = 0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hs.ne')).resolve_left
      (mul_pos (inv_pos.mpr hv) hu).ne'
    obtain ⟨b,hb,hb'⟩ := hb h0
    refine ⟨c.v₀⁻¹ * c.unitScale ^ 2 * b / √c.unitScale, by positivity,fun s => ?_⟩
    simp only [rescaled,Pi.smul_apply,smul_eq_mul,dilate,hb']
    field_simp

lemma Frame.nonzero (h : Frame 0 R) : False := by
  obtain ⟨a,ha,hb⟩ := h.aligned 0
  have h0 := (mul_eq_zero.mp (ha 0).symm).resolve_right (h.pos _).ne'
  obtain ⟨b,hb,he⟩ := hb h0
  have he' : (0:ℝ) = b * R (0,0) := by simpa [dy] using he 0
  exact mul_ne_zero hb (h.pos _).ne' he'.symm

lemma UnitFrame.direction {W : Field} (hc : c.Lines) (hf : ContDiff ℝ ∞ W)
    (h : UnitFrame W R) : Direction c W (rescaled c R) := by
  have h' := frame_rescaled hc hf h.toFrame
  have hn : dy W ≠ 0 := fun he => Frame.nonzero (R := R) (he ▸ h.toFrame)
  refine ⟨rescaled_smooth h.smooth c,h'.pos,h'.unit,rescaled_decay hc h.smooth h.decay,
    fun he => ?_,fun he => ?_,fun _ => h'.aligned⟩
  · exact (hn (by rw [he]; ext; simp [dy])).elim
  · exact (hn (by rw [he]; ext; simp [dy,liftLine])).elim

end Tangential.Deformation

