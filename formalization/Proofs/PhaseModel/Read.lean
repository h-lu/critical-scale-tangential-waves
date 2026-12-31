module
public import Proofs.PhaseModel.Right

/-! The coupled equation and prescribed flux as pointwise normal-profile identities. -/
@[expose] public noncomputable section
namespace Tangential.PhaseModel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar PhaseRadial PhaseSolve
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p : Point} {U : Set Point} {Y W : Point → H c.LStar} {m n : Point → ℝ} {u v w : Data}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hu : DiskDomain c U)

def linear (k d : ℝ) (B w v : Data) (p : Point) (s : ℝ) :=
  -dn (dn v) p s - k^2 * theta (theta v) p s +
    2*(B p s - w p s)*v p s - 2*k*d*theta (theta w) p s

def variation (k d : ℝ) (w v : Data) (p : Point) :=
  2*k*mean (theta w) (theta v) p + d*mean (theta w) (theta w) p

variable (hv : Family U v) (hw : Coupled b U (load c v) m W n)
include h hu hv hw

lemma read_equation (hp : p ∈ U) (s : ℝ) :
    linear (frequency c p) (n p) (stretchLine c.upper) (primary b) (view b W) p s = v p s := by
  have hk : 0 < frequency c p := PhaseRadial.k_pos h (hu.small p hp)
  have he := PhaseDecay.equation b (div_pos hk b.lines.kStar_pos)
    (disk_core b h (hu.small p hp)) (PhaseOrbit.core c (rhs b v n) p) (forced b h hu hv hw hp)
    (s,0)
  have hl := hu.stable.flow.lap (family b h hu hv hw).param hp (frequency c) s
  rw [orbit_physical b (γ:=sweep) (X:=W) (hw.cov.spin p hp),he] at hl
  simp only [stretch_apply,mul_zero,PhaseOrbit.trace b hu.stable (rhs_family b h hu hv hw.basic) hp]
    at hl
  change 2 * (c.upper s - primary b p s) * view b W p s - rhs b v n p s =
    dn (dn (view b W)) p s + frequency c p ^ 2 * theta (theta (view b W)) p s at hl
  simp only [rhs,Pi.sub_apply,Pi.mul_apply,scalar] at hl
  rw [linear,stretchLine]
  linarith only [hl]

lemma read_flux (hp : p ∈ U) :
    variation (frequency c p) (n p) (primary b) (view b W) p = m p := by
  rw [variation,mass b h hu hp,← linear_flux b h hu hw.cov (family b h hu hv hw) hp]
  exact hw.flux _ hp

omit h hu hv hw
def gauge (c : Cells) (u : Data) (p : Point) :=
  pair (some tau) (wave u p) (tensor c.φ sin) = 0

include b in
lemma harmonic :
    (-c.normalizer) • stretch c.kStar⁻¹ (c.harmonic (-1)) = tensor c.φ sin := by
  funext z
  have hs := PhaseDisk.second b z
  rw [b.angles_eq,b.tone_B] at hs
  rw [Pi.smul_apply,smul_eq_mul,hs,tensor]
  have := b.lines.normalizer_pos
  field_simp

include hw in
lemma read_gauge (hp : p ∈ U) (hz : p.2.2 = polar j 0) (hj : 0 ≤ j) :
    gauge c (view b W) p := by
  have he : b.phaseCoeff (-1) (W p) = 0 := by
    rcases hj.eq_or_lt with he|hj
    · have h0 : PhaseScalar.level p = 0 := by rw [PhaseScalar.level,hz,act_eq hj,← he]
      have ht := fixed_origin b hw.cov hp h0
      have ha := PhaseDisk.right b π (W p)
      rw [ht,cos_pi,sin_pi,zero_mul,add_zero,neg_one_mul] at ha
      linarith
    have ha := hw.gauge p hp
    rw [hz,at_ray b hj] at ha
    exact ha
  rw [gauge,wave_view b (hw.cov.spin _ hp),← harmonic b,b.angles_eq,pair_smul_right,
    pair_stretch (b.B_l2 _) (b.lines.harmonic_core (-1)).l2 (inv_pos.mpr b.lines.kStar_pos)
      (Cells.Lines.critical_rescale c),← b.phaseCoeff_pair,he,mul_zero,mul_zero]

end Tangential.PhaseModel
