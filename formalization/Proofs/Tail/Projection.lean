module
public import Proofs.Frequency.Finish

/-! Integration by parts in the normal direction and the scalar
equation of each normal mode. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {f g W : Field} {c : Cells} {φ : Line} {a : ℝ}

lemma NormalDecay.green_x (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (h₀ : NormalDecay f) (h₁ : NormalDecay (dx f)) (h₂ : NormalDecay (dx (dx f)))
    (k₀ : NormalDecay g) (k₁ : NormalDecay (dx g)) (k₂ : NormalDecay (dx (dx g)))
    (z : ℝ) : sectionInt (dx (dx f)*g) z = sectionInt (f*dx (dx g)) z := by
  have df := hf.differentiable (by decide)
  have dg := hg.differentiable (by decide)
  have m₁ := (h₁.prod k₀).integral_dx (by
    rw [dx_mul (diff_dx hf) dg]; exact (h₂.prod k₀).add (h₁.prod k₁))
    ((diff_dx hf).mul dg) z
  have m₂ := (h₀.prod k₁).integral_dx (by
    rw [dx_mul df (diff_dx hg)]; exact (h₁.prod k₁).add (h₀.prod k₂))
    (df.mul (diff_dx hg)) z
  rw [dx_mul (diff_dx hf) dg,(h₂.prod k₀).int_add (h₁.prod k₁)] at m₁
  rw [dx_mul df (diff_dx hg),(h₁.prod k₁).int_add (h₀.prod k₂)] at m₂
  linarith

namespace Tail

def proj (φ : Line) (W : Field) : Line := fun z => ∫ s, W (s,z)*φ s
def source (φ : Line) (W : Field) : Line := fun z => ∫ s, W (s,z)^2*φ s

lemma proj_deriv (h : Differentiable ℝ f) (hf : NormalDecay f)
    (hg : NormalDecay (dy f)) (hφ : NormalDecay (liftLine φ)) (z : ℝ) :
    HasDerivAt (proj φ f) (proj φ (dy f) z) z :=
  (hf.prod hφ).integral_deriv (hg.prod hφ)
    (fun s t => (slice_y h (s,t)).mul_const (φ s)) z

lemma mode_x (hc : c.Lines) (hm : LineMode c.upper a φ)
    (hf : ContDiff ℝ 2 f) (h₀ : NormalDecay f) (h₁ : NormalDecay (dx f))
    (h₂ : NormalDecay (dx (dx f))) (z : ℝ) :
    proj φ (dx (dx f)) z = ∫ s, f (s,z)*deriv (deriv φ) s := by
  have hd := hm.decay hc.isUpper.confines
  have he := NormalDecay.green_x hf (contDiff_line hm.1) h₀ h₁ h₂ hd
    (by rw [dx_line]; exact hm.first_decay hc.isUpper.confines hc.1)
    (by rw [dx_line,dx_line]; exact hm.second_decay hc.isUpper.confines hc.1) z
  rw [dx_line,dx_line] at he
  exact he

lemma equation (hc : c.Lines) (hm : LineMode c.upper a φ)
    (h : PositiveCell c.upper W) (z : ℝ) :
    proj φ (dy (dy W)) z = a * proj φ W z - source φ W z := by
  have hφ := hm.decay hc.isUpper.confines
  obtain ⟨hw,hx,_,hxx,_,hyy⟩ := h.normals hc.isUpper
  have hi := mode_x hc hm h.1.1 hw hx hxx z
  have hv : Integrable (fun s => W (s,z)*deriv (deriv φ) s) :=
    (hw.prod (hm.second_decay hc.isUpper.confines hc.1)).slice z
  have hk : Integrable (fun s => a * (W (s,z)*φ s)) := ((hw.prod hφ).slice z).const_mul a
  have hl : Integrable (fun s => W (s,z)^2*φ s) := (hw.sq.prod hφ).slice z
  apply add_right_cancel (b:=proj φ (dx (dx W)) z)
  conv_rhs => rw [hi]
  unfold proj source
  have hi₁ : Integrable (fun s => dy (dy W) (s,z)*φ s) := (hyy.prod hφ).slice z
  have hi₂ : Integrable (fun s => dx (dx W) (s,z)*φ s) := (hxx.prod hφ).slice z
  have hi₃ : Integrable (fun s => a*(W (s,z)*φ s) - W (s,z)^2*φ s) := hk.sub hl
  rw [← integral_const_mul,← integral_sub hk hl,← integral_add hi₃ hv,← integral_add hi₁ hi₂]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have hh := congrArg (· * φ s) (h.1.2 (s,z))
  simp only [lap,Pi.add_apply] at hh
  linarith only [hh,congrArg (W (s,z) * ·) (hm.2.2.2 s)]

lemma source_cont (hc : c.Lines) (hm : LineMode c.upper a φ)
    (h : PositiveCell c.upper W) : Continuous (source φ W) := by
  have hφ := hm.decay hc.isUpper.confines
  obtain ⟨hw,_,hy,_⟩ := h.normals hc.isUpper
  have hd := h.1.1.differentiable (by decide)
  have hh : NormalDecay (dy (W*W)) := by
    rw [dy_mul hd hd]; exact (hy.prod hw).add (hw.prod hy)
  unfold source
  simp only [pow_two]
  exact continuous_iff_continuousAt.mpr fun z =>
    (proj_deriv (hd.mul hd) (hw.prod hw) hh hφ z).continuousAt

end Tail
end Tangential
