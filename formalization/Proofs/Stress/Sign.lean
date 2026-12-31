module
public import Proofs.Stress.Conservation

/-! Evaluation at a turning section and strict positivity at a trough. -/
public noncomputable section
namespace Tangential
open MeasureTheory Set
variable {c : Cells} {W : Field} {V : Line} {T z : ℝ}

lemma NormalDecay.positive {f : Field} (h : NormalDecay f) (hp : ∀ x, 0 < f (x,z)) :
    0 < sectionInt f z :=
  integral_pos_of_integrable_nonneg_ne_zero
    (h.1.comp (continuous_id.prodMk continuous_const)) (h.slice z)
    (fun s => (hp s).le) (x := 0) (hp _).ne'

namespace PositiveCell
variable (h : PositiveCell V W) (hV : IsUpper V)
include h hV

lemma cube_pos (z : ℝ) : 0 < ∫ s, W (s,z)^3 :=
  (h.normal_decay hV).cube.positive fun _ => pow_pos (h.2.2 _) _

lemma turning (hz : ∀ s, dy W (s,z) = 0) :
    sectionInt (stressDensity V W) z =
      (∫ s, W (s,z)^3)/6 + (∫ s, W (s,z)*dy (dy W) (s,z))/2 := by
  obtain ⟨hw,hx,_,hxx,_,hyy⟩ := h.normals hV
  have hd := h.1.1.differentiable (by decide)
  have hh : NormalDecay (dx (W*dx W)) := by
    rw [dx_mul hd (diff_dx h.1.1)]
    exact (hx.prod hx).add (hw.prod hxx)
  have he (s : ℝ) : stressDensity V W (s,z) =
      dx (W*dx W) (s,z)/2 + (W (s,z)^3/6 + W (s,z)*dy (dy W) (s,z)/2) := by
    rw [stressDensity,hz s,dx_mul hd (diff_dx h.1.1)]
    have hk := congrArg (W (s,z) * ·) (h.1.2 (s,z))
    simp only [lap,Pi.mul_apply,Pi.add_apply] at hk ⊢
    linarith only [hk]
  have h0 := (hw.prod hx).integral_dx hh (hd.mul (diff_dx h.1.1)) z
  have h1 : Integrable (fun s => W (s,z)^3/6) := (hw.cube.div 6).slice z
  have h2 : Integrable (fun s => W (s,z)*dy (dy W) (s,z)/2) :=
    ((hw.prod hyy).div 2).slice z
  have h3 : Integrable (fun s => W (s,z)^3/6 + W (s,z)*dy (dy W) (s,z)/2) := h1.add h2
  unfold sectionInt at h0 ⊢
  simp_rw [he]
  rw [integral_add ((hh.div 2).slice z) h3,integral_div,h0,zero_div,zero_add,
    integral_add h1 h2,integral_div,integral_div]

end PositiveCell

lemma Cells.Lines.hStar_value (hc : c.Lines) :
    c.HStar = (∫ s, c.w₀ s ^ 3) / 6 := by
  have hw := hc.deficit.lift hc.isUpper.continuous
  have hh := hw.turning hc.isUpper (z := 0) (by simp)
  simpa only [dy_line,dy_zero,Pi.zero_apply,mul_zero,integral_zero,zero_div,add_zero] using! hh

lemma Cells.Lines.hStar_pos (hc : c.Lines) : 0 < c.HStar := by
  rw [hc.hStar_value]
  exact div_pos ((hc.deficit.lift hc.isUpper.continuous).cube_pos hc.isUpper 0) (by norm_num)

lemma Cells.Lines.trough_stress (hc : c.Lines) (h : Wave c.upper W T) :
    (∫ s, W (s,T/2)^3)/6 < c.stress W 0 := by
  rw [← hc.stress_constant W h.1 (T/2)]
  change _ < sectionInt (stressDensity _ _) _
  rw [h.1.turning hc.isUpper h.dy_half]
  apply lt_add_of_pos_right
  obtain ⟨hw,_,_,_,_,hyy⟩ := h.1.normals hc.isUpper
  exact half_pos ((hw.prod hyy).positive (z := T/2)
    (fun s => mul_pos (h.1.2.2 _) (h.trough_pos hc.isUpper s)))

lemma Cells.Lines.wave_stress (hc : c.Lines) (h : Wave c.upper W T) :
    0 < c.stress W 0 :=
  (div_pos (h.1.cube_pos hc.isUpper (T/2)) (by norm_num : (0:ℝ) < 6)).trans
    (hc.trough_stress h)

end Tangential

