module
public import Proofs.ModeScale.Equation

/-! Differentiation of the projected value on a fixed compact normal band. -/
@[expose] public noncomputable section
namespace Tangential.ModeIntegral
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure ModeBounds ModeChart ModeWindow ModeCompact ModeScale
open Wall.Blowup Deformation

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {u v : Field} {B M D L : ℝ} {b : ModePeak.Bounds L}

def Cut (ρ h : ℝ) (r : Field) := ∀ p : Pt, ρ⁻¹*p.1 ∉ ReflectLift.band h → r p = 0

lemma Cut.near (hr : Cut ρ h r) (hp : ρ⁻¹*p.1 ∉ ReflectLift.band h) : r =ᶠ[𝓝 p] 0 := by
  have hc : Continuous (fun z : Pt => ρ⁻¹*z.1) := continuous_const.mul continuous_fst
  exact (hc.continuousAt (x:=p)).eventually (isClosed_Icc.isOpen_compl.mem_nhds hp)
    |>.mono fun q hq => hr q hq

lemma Cut.tangent (hr : Cut ρ h r) : Cut ρ h (dy r) := by
  intro p hp
  exact ((TubeLap.dy_congr (hr.near hp)).eq_of_nhds).trans (congrFun dy_zero p)

lemma Cut.mul (hr : Cut ρ h r) (f : Field) : Cut ρ h (f*r) := by
  intro p hp
  rw [Pi.mul_apply,hr p hp,mul_zero]

lemma Cut.interval (hr : Cut ρ h r) (hρ : 0 < ρ) (t : ℝ) :
    (∫ s : ℝ, r (s,t)) = ∫ s in -(ρ*(2/√h))..ρ*(2/√h), r (s,t) := by
  rw [intervalIntegral.integral_of_le (neg_le_self (by positivity)),← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  apply hr
  intro he
  apply hs
  rw [mem_Icc,← abs_le,← inv_mul_le_iff₀ hρ,← abs_of_pos (inv_pos.mpr hρ),← abs_mul]
  exact abs_le.mpr he

lemma integral_derivative (hf : ContDiff ℝ ∞ f) (hr : Cut ρ h f) (hρ : 0 < ρ) (t : ℝ) :
    deriv (fun z => ∫ s, f (s,z)) t = ∫ s, dy f (s,t) := by
  rw [show (fun z => ∫ s, f (s,z)) = fun z =>
        ∫ s in -(ρ*(2/√h))..ρ*(2/√h), f (s,z) from funext (hr.interval hρ),
    hr.tangent.interval hρ]
  let F : Field := fun p => f (p.2,p.1)
  have hh : ContDiff ℝ ∞ F := hf.comp (contDiff_snd.prodMk contDiff_fst)
  have he := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    (hh.of_le (m:=1) (by simp)).contDiffOn (x₀:=t) (a:=-(ρ*(2/√h)))
    (b:=ρ*(2/√h)) (subset_univ _)
  refine he.2.deriv.trans (intervalIntegral.integral_congr fun s _ => ?_)
  exact (dx_eq (f:=F) (p:=(t,s)) (hh.differentiable (by simp) _)).symm

lemma projected_derivative (hf : ContDiff ℝ ∞ f) (hr : ContDiff ℝ ∞ r)
    (hc : Cut ρ h r) (hρ : 0 < ρ) (t : ℝ) :
    deriv (proj r f) t = ∫ s, dy f (s,t)*r (s,t) + f (s,t)*dy r (s,t) := by
  have he := integral_derivative (f:=f*r) (hf.mul hr) (hc.mul f) hρ t
  rw [dy_mul (hf.differentiable (by simp)) (hr.differentiable (by simp))] at he
  exact he

end Tangential.ModeIntegral
