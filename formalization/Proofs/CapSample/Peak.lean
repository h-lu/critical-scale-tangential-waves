module
public import Proofs.CapSample.Choice
public import Proofs.ModePeak.Penalize

/-! A quadratic contact test keeps every half-height point at bounded normal distance. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift CapField CapTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ}

namespace View
variable (w : View d a D)

def arc := w.h*w.t
def arg := CylPath.phase d w.h 1 w.I w.δ w.t
def V := coeff d w.h w.t w.I w.δ w.η w.v
def point : Pt := (w.s,0)

lemma center_limit (x : Pt) (hx : rad2 w.point x ≤ 1) : |x.2| ≤ w.size := by
  have he := (ModePeak.coordinates hx).2
  rw [point,sub_zero] at he
  exact he.trans w.width

lemma lap_bound (x : Pt) (hx : |x.2| ≤ w.size) : |lap w.v x| ≤ 2*(D*(1+|x.1|))+1 := by
  have he := (w.approx x hx).trans w.unit
  have hv : |w.V x * w.v x| ≤ D*(1+|x.1|)*2 := by
    rw [abs_mul]
    exact mul_le_mul (w.growth x).2 (w.sup x hx) (abs_nonneg _) ((abs_nonneg _).trans (w.growth x).2)
  have ht := (abs_sub_abs_le_abs_sub _ _).trans he
  change |lap w.v x| - |w.V x*w.v x| ≤ 1 at ht
  linarith only [ht,hv]

lemma contact : ∃ x, rad2 w.point x ≤ 1 ∧ w.V x ≤ 18 := by
  let r := (w.v w.point)⁻¹
  let u := r • w.v
  have hp : 1/2 ≤ |w.v w.point| := w.peak
  have hn : 0 < |w.v w.point| := lt_of_lt_of_le (by norm_num) hp
  have hr : |r| ≤ 2 := by
    rw [show |r| = _ from abs_inv _,inv_le_iff_one_le_mul₀ hn]
    linarith
  have hu : ContDiff ℝ ∞ u := w.reg.const_smul r
  have h₀ : u w.point = 1 := inv_mul_cancel₀ (abs_pos.mp hn)
  have hs (x : Pt) (hx : rad2 w.point x ≤ 1) : u x ≤ 4 := by
    apply (le_abs_self _).trans
    rw [show u x = r*w.v x from rfl,abs_mul]
    exact (mul_le_mul hr (w.sup x (w.center_limit x hx)) (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
  obtain ⟨x,hx⟩ := ModePeak.contact hu h₀ (by norm_num) hs
  have he := (w.approx x (w.center_limit x hx.disk)).trans w.unit
  have ht : |lap u x - w.V x*u x| ≤ 2 := by
    rw [show lap u = r • lap w.v from lap_smul ..,Pi.smul_apply,smul_eq_mul,
      show u x = r*w.v x from rfl,mul_left_comm _ r,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) he).trans hr
  have hl : lap u x ≤ 16 := by
    rw [lap,Pi.add_apply]
    linarith only [hx.normal,hx.tangent]
  refine ⟨x,hx.disk,?_⟩
  by_contra! hv
  have hlarge := mul_lt_mul_of_pos_right hv (by linarith [hx.large] : 0 < u x)
  linarith only [hlarge,(abs_le.mp ht).1,hl,hx.large]

lemma normal (ha : 0 < a) : |w.s| ≤ (18+D)/a + 1 := by
  obtain ⟨x,hx,hv⟩ := w.contact
  have h₁ := (ModePeak.coordinates hx).1
  change |x.1-w.s| ≤ 1 at h₁
  have h₂ : |x.1| ≤ (18+D)/a := (le_div_iff₀' ha).mpr (by
    have hy : a*|x.1| - D ≤ w.V x := (w.growth x).1
    linarith only [hy,hv])
  linarith only [h₁,h₂,abs_sub_abs_le_abs_sub w.s x.1,abs_sub_comm w.s x.1]

end View

end Tangential.CapSample
