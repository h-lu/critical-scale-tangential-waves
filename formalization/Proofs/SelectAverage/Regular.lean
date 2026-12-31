module
public import Proofs.SelectAverage.Zero
public import Proofs.Refined.Spacing

/-! The normalized stress is C¹ through the pulse locus and satisfies the original moving-center and spacing predicates. -/
@[expose] public noncomputable section
namespace Tangential.SelectAverage
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

def speedH (g : Geometry) (c : Cells) (H : Line) : Line := fun y =>
  4 * SelectCell.drift g y * (c.k (c.j (H y)) * c.j (H y))

lemma speed_cont (d : Built g c A I₀) (hH : Continuous H) (hh : ∀ y, H y ∈ Icc 0 c.HStar) :
    Continuous (speedH g c H) := by
  have hj := d.act.j_cont.comp_continuous hH hh
  have hk := d.act.k_cont.comp_continuous hj (fun y => d.act.j_bij.mapsTo (hh y))
  exact (continuous_const.mul (drift_cont d.geo)).mul (hk.mul hj)

namespace Selected
variable (w : Chosen d B L U S)
include w

lemma positive (hp : 0 < SelectCell.level g S y) :
    HasDerivAt (SelectCell.level g S) (speedH g c (SelectCell.level g S) y) y := by
  have hd := slow w (y:=y) ⟨hp,(SelectCell.Chosen.range w y).2⟩
  have hf := ((scale_reg d.geo).differentiable (by simp) y).hasDerivAt
  have hh := hd.div (hf.pow 5) (pow_ne_zero _ (scale_pos d.geo y).ne')
  have hρ := scale_pos d.geo y
  convert hh using 1
  · rfl
  simp only [speedH,ode,SelectCell.drift,Pi.pow_apply]
  norm_num
  field_simp
  ring

lemma every (y : ℝ) : HasDerivAt (SelectCell.level g S) (speedH g c (SelectCell.level g S) y) y := by
  rcases (SelectCell.Chosen.range w y).1.eq_or_lt with hz|hp
  · have hc := SelectCell.Chosen.normalized w
    have hv := speed_cont d hc (SelectCell.Chosen.range w)
    have ht : speedH g c (SelectCell.level g S) y = 0 := by
      rw [speedH,← hz,c.j_zero,d.act.end_value,zero_mul,mul_zero]
    rw [ht]
    exact at_zero hc hv.continuousAt hz.symm ht (Eventually.of_forall fun z he =>
      positive w (lt_of_le_of_ne (SelectCell.Chosen.range w z).1 he.symm))
  exact positive w hp

lemma smooth : ContDiff ℝ 1 (SelectCell.level g S) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun y => (every w y).differentiableAt,?_⟩
  rw [show deriv (SelectCell.level g S) = speedH g c (SelectCell.level g S) from funext fun y => (every w y).deriv]
  exact speed_cont d (SelectCell.Chosen.normalized w) (SelectCell.Chosen.range w)

theorem limits : g.StressLimits c A L U (SelectCell.level g S) := SelectCell.Chosen.stress w (smooth w)

theorem spacing : g.Spacing c L U (SelectCell.level g S) :=
  Refined.spacing d.act.planar d.geo d.upper B w.pos L U w.seq _ (limits w)

end Selected

end Tangential.SelectAverage
