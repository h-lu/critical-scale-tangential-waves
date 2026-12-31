module
public import Proofs.ModeAxis.Jets

/-! From translated section limits to localized tests, with all derivatives needed by the cell equation. -/
@[expose] public noncomputable section
namespace Tangential.ModeAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModeChart ModeWindow ModeCompact ModeScale ModeIntegral
open Wall.Blowup Rates SmoothLimit
open _root_.Tangential.Geometry

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {k : ℝ} {B K : ℝ} {A : ℝ → Field} {m : ℕ}

variable {R₀ : Solutions}

def axes (ρ : ℝ) (H Y : Steps) (R₀ : Solutions) : Solutions :=
  fun n => axis ρ (H n) (Y n) (R₀ n)
def speeds (g : Geometry) (ρ : ℝ) (H Y : Steps) (R₀ : Solutions) : Solutions :=
  fun n => velocity g ρ (H n) (Y n) (R₀ n)
def actions (g : Geometry) (ρ : ℝ) (H Y : Steps) (W R₀ : Solutions) : Solutions :=
  fun n => ModeScale.action g ρ (H n) (Y n) (W n) (R₀ n)
def potentials (g : Geometry) (ρ : ℝ) (H Y : Steps) (W : Solutions) : Solutions :=
  fun n => ModeScale.potential g ρ (H n) (Y n) (W n)

lemma cut_pull (hr : TubeLap.Profile g h r) (ρ y k : ℝ) :
    Cut ρ h (k • ModeScale.pull ρ h y r) := by
  intro p hp
  rw [Pi.smul_apply,ModeScale.read,hr.zero _ hp,smul_zero]

lemma edge (e : Jets F) (hc : ∀ n, Cut ρ (H n) (F n)) (hp : Points F f) :
    Edge ρ H F f := by
  have h := bounded e
  have ht := h.limit hp
  have hy := h.y.limit (h.next hp).2.2
  exact ⟨⟨h.smooth,hc,e.base,SmoothLimit.follows ht,ht.1.continuous⟩,
    ⟨h.y.smooth,fun n => (hc n).tangent,e.tangent.base,SmoothLimit.follows hy,hy.1.continuous⟩,
    ht.1.of_le (by simp)⟩

lemma points_axis (hρ : 0 < ρ) (hp :
    LocalSmooth (fun n => slide (H n) (Y n) (R₀ n))
      (fun x => √ρ * R (ρ*x.1,ρ*x.2))) : Points (axes ρ H Y R₀) R := by
  intro p
  have he := ((SmoothLimit.follows hp).point (contract ρ p)).const_mul (√ρ)⁻¹
  simp only [contract,mul_inv_cancel_left₀ hρ.ne',Prod.mk.eta,
    inv_mul_cancel_left₀ (sqrt_pos.mpr hρ).ne'] at he
  exact he

lemma speed_limit (d : TubeLimit.Center g H Y y)
    (hb : ∀ n, Setup g (H n) (R₀ n)) (he : Edge ρ H (axes ρ H Y R₀) R) :
    Points (speeds g ρ H Y R₀) ((-2:ℝ) • dy R) := by
  intro p
  have ht := drift_limit d ρ (x:=p) tendsto_const_nhds
  have hp := ((he.tangent.limit.point p).const_mul (-2)).add (ht.mul (he.limit.point p))
  rw [zero_mul,add_zero] at hp
  exact hp.congr fun n => (congrFun (velocity_eq (hb n).geo (TubeLap.base (hb n)).smooth
    ρ (H n) (Y n)) p).symm

lemma action_limit (d : TubeLimit.Center g H Y y) (hR : ∀ n, ContDiff ℝ ∞ (R₀ n))
    (e : Jets (axes ρ H Y R₀))
    (he : Points (axes ρ H Y R₀) R)
    (hV : Follows (potentials g ρ H Y W) V) :
    Follows (actions g ρ H Y W R₀) (MovingTest.op V R) := by
  have hu := bounded e
  have hx := (hu.next he).2.1
  have hy := (hu.next he).2.2
  have hxx := SmoothLimit.follows (hu.x.x.limit (hu.x.next hx).2.1)
  have hyy := SmoothLimit.follows (hu.y.y.limit (hu.y.next hy).2.2)
  intro p X hX
  have ha := metric_limit d ρ hX
  have hh := ((((hyy p X hX).neg.add ((drift_limit d ρ hX).mul
    (SmoothLimit.follows (hu.y.limit hy) p X hX))).sub ((ha.pow 2).mul (hxx p X hX))).sub
      ((ha.mul (normal_limit d ρ hX)).mul (SmoothLimit.follows (hu.x.limit hx) p X hX))).add
      (((ha.pow 2).mul (hV p X hX)).mul (SmoothLimit.follows (hu.limit he) p X hX))
  have hf : MovingTest.op V R p =
      -dy (dy R) p + 0*dy R p - 1^2*dx (dx R) p - 1*0*dx R p + 1^2*V p*R p := by
    simp only [MovingTest.op,Pi.sub_apply,Pi.mul_apply,lap,Pi.add_apply]
    ring
  rw [hf]
  exact hh.congr fun n => (congrFun (action_eq d.geo (hR n) ρ (H n) (Y n) (W n)) (X n)).symm

end Tangential.ModeAxis
