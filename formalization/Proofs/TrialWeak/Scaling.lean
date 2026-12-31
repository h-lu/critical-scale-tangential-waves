module
public import Proofs.TrialWeak.Transfer

/-! The exact Jacobian on the positive half strip. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect

def window := Ioo (0:ℝ) 9 ×ˢ Ioo (0:ℝ) π

lemma window_open : IsOpen window := isOpen_Ioo.prod isOpen_Ioo
lemma subset_strip : window ⊆ Trials.strip := fun _ hp => ⟨hp.1.1,hp.2⟩
lemma strip_open : IsOpen Trials.strip := isOpen_Ioi.prod isOpen_Ioo

def σ : Pt ≃ₜ Pt where
  toFun p := (9*p.1,π*p.2)
  invFun p := (p.1/9,p.2/π)
  left_inv p := by ext <;> dsimp <;> field_simp
  right_inv p := by ext <;> dsimp <;> field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma preimage : σ ⁻¹' window = box := by
  ext p
  change ((0 < 9*p.1 ∧ 9*p.1 < 9) ∧ (0 < π*p.2 ∧ π*p.2 < π)) ↔ _
  rw [mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<9),
      mul_lt_iff_lt_one_right (by norm_num : (0:ℝ)<9),
      mul_pos_iff_of_pos_left pi_pos,mul_lt_iff_lt_one_right pi_pos]
  rfl

lemma volume_scale :
    Measure.map σ (volume.restrict sqr) = ENNReal.ofReal (9*π)⁻¹ • volume.restrict window := by
  have hs (r : ℝ) (hr : 0 < r) : Measure.map (fun x : ℝ => r*x) volume =
      ENNReal.ofReal r⁻¹ • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
    simpa only [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hr),smul_eq_mul] using h
  have hm : Measure.map σ volume = ENNReal.ofReal (9*π)⁻¹ • volume := by
    change Measure.map (Prod.map (fun x : ℝ => 9*x) (fun y : ℝ => π*y)) (volume.prod volume) =
      _ • (volume.prod volume)
    have hx : Measurable (fun x : ℝ => 9*x) := by fun_prop
    have hy : Measurable (fun y : ℝ => π*y) := by fun_prop
    rw [← Measure.map_prod_map _ _ hx hy,hs 9 (by norm_num),hs π pi_pos,
      Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul
      (by positivity),mul_inv]
  rw [← open_measure,← preimage,← Measure.restrict_map σ.measurable window_open.measurableSet,
    hm,Measure.restrict_smul]

def scaled (f : Field) : Field := f ∘ σ
lemma scaled_val (f : Field) (p : Pt) : scaled f p = f (9*p.1,π*p.2) := rfl
lemma scaled_pull (f : Field) : scaled f = pull 1 f := by ext p; rw [scaled_val,pull,div_one]

lemma scaled_L {f : Field} (hf : Wall.L Trials.strip f) : Wall.L sqr (scaled f) := by
  apply σ.measurableEmbedding.memLp_map_measure_iff.mp
  rw [volume_scale]
  exact (hf.mono_measure (Measure.restrict_mono_set _ subset_strip)).smul_measure ENNReal.ofReal_ne_top

lemma avg_scaled (f : Field) : J (scaled f) = (9*π)⁻¹ * ∫ p in window, f p := by
  have he := σ.measurableEmbedding.integral_map (μ:=volume.restrict sqr) f
  rw [volume_scale,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at he
  exact he.symm

lemma M_scaled (f g : Field) :
    M (scaled f) (scaled g) = (9*π)⁻¹ * ∫ p in window, f p * g p :=
  avg_scaled (f*g)

end Tangential.TrialWeak
