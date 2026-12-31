module
public import Proofs.Stress.Integral

/-! Conservation of the normal stress, without symmetry or periodicity. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set
variable {c : Cells} {W : Field} {V : Line}

def stressDensity (V : Line) (W : Field) : Field := fun x =>
  dx W x^2/2 - dy W x^2/2 + V x.1 * W x^2 - W x^3/3

namespace PositiveCell
variable (hw : PositiveCell V W) (hV : IsUpper V)
include hw hV

lemma density_decay : NormalDecay (stressDensity V W) := by
  obtain ⟨h,hx,hy,_⟩ := hw.normals hV
  exact (((hx.sq.div 2).sub (hy.sq.div 2)).add (h.sq.mul_left (NormalBound.upper hV))).sub
    (h.cube.div 3)

lemma stress_flux : NormalDecay (dx (dx W * dy W)) := by
  obtain ⟨_,hx,hy,hxx,hxy,_⟩ := hw.normals hV
  rw [dx_mul (diff_dx hw.1.1) (diff_dy hw.1.1)]
  exact (hxx.prod hy).add (hx.prod hxy)

omit hV in
lemma stress_point (s z : ℝ) :
    HasDerivAt (fun t => stressDensity V W (s,t)) (dx (dx W * dy W) (s,z)) z := by
  have h := slice_y (hw.1.1.differentiable (by decide)) (s,z)
  have hx := slice_y (diff_dx hw.1.1) (s,z)
  have hy := slice_y (diff_dy hw.1.1) (s,z)
  have hd := ((((hx.pow 2).div_const 2).sub ((hy.pow 2).div_const 2)).add
    ((h.pow 2).const_mul (V s))).sub ((h.pow 3).div_const 3)
  convert hd using 1
  · rfl
  · rw [dx_mul (diff_dx hw.1.1) (diff_dy hw.1.1),commute hw.1.1]
    have he := congrArg (· * dy W (s,z)) (hw.1.2 (s,z))
    simp only [lap,Pi.mul_apply,Pi.add_apply] at he ⊢
    norm_num
    linarith only [he]

lemma stress_deriv (z : ℝ) : HasDerivAt (sectionInt (stressDensity V W)) 0 z := by
  obtain ⟨_,hx,hy,_⟩ := hw.normals hV
  have hh := (hx.prod hy).integral_dx (hw.stress_flux hV)
    ((diff_dx hw.1.1).mul (diff_dy hw.1.1)) z
  have hd := (hw.density_decay hV).integral_deriv (hw.stress_flux hV) hw.stress_point z
  rwa [hh] at hd

lemma conservation (z r : ℝ) :
    sectionInt (stressDensity V W) z = sectionInt (stressDensity V W) r :=
  is_const_of_deriv_eq_zero (fun t => (hw.stress_deriv hV t).differentiableAt)
    (fun t => (hw.stress_deriv hV t).deriv) z r

end PositiveCell

lemma Pulse.stress_integrable (h : Pulse V W) (hV : IsUpper V) :
    Integrable (stressDensity V W) := by
  have hh := h.1.localized hV (t := none) (h.decays hV) 1
  have h1 := hh.first.loc.sq.div_const 2
  have h2 := hh.second.loc.sq.div_const 2
  have h3 := ((hh.loc.mul hh.loc.1).mul_left (NormalBound.upper hV)).integrable
  have h4 := ((hh.loc.mul hh.loc.1).mul hh.loc.1).integrable.div_const 3
  have hi : IntegrableOn (stressDensity V W) (region none) := by
    have he : stressDensity V W = ((fun x => dx W x^2/2) - (fun x => dy W x^2/2)) +
        liftLine V * (W*W) - (fun x => ((W*W)*W) x / 3) := by
      ext x
      simp only [stressDensity,liftLine,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
      ring
    rw [he]
    exact ((h1.sub h2).add h3).sub h4
  simpa only [region,integrableOn_univ] using hi

lemma Pulse.stress_zero (h : Pulse V W) (hV : IsUpper V) (z : ℝ) :
    sectionInt (stressDensity V W) z = 0 := by
  have hi : Integrable (stressDensity V W) (volume.prod volume) := h.stress_integrable hV
  have h0 : Integrable (fun _ : ℝ => sectionInt (stressDensity V W) z) :=
    hi.integral_prod_right.congr (Filter.Eventually.of_forall fun t => h.1.conservation hV t z)
  by_contra he
  exact ((not_isFiniteMeasure_iff (μ := (volume : Measure ℝ))).mpr (by simp))
    (integrable_const_iff_isFiniteMeasure he |>.mp h0)

lemma Cells.Lines.stress_constant (hc : c.Lines) (W : Field) (h : PositiveCell c.upper W) (z : ℝ) :
    c.stress W z = c.stress W 0 := h.conservation hc.isUpper _ _

lemma Cells.Lines.pulse_stress (hc : c.Lines) (W : Field) (h : Pulse c.upper W) :
    c.stress W 0 = 0 := h.stress_zero hc.isUpper _

end Tangential

