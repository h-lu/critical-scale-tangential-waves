module
public import Proofs.ModeGaussian.Pairs

/-! Convergence of all three data pairs at a moving marked coordinate. -/
@[expose] public noncomputable section
namespace Tangential.ModeGaussian
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeScale ModeIntegral ModeAxis ModeTrack
open Wall.Blowup Reflection

variable {g : Geometry} {c : Cells} {h a ρ y s t L B η S : ℝ} {ξ : Line}
  {P : Wall.Layer.Patch g} {H Y Z E D : Steps} {Q : ℕ → Pt} {F R₀ : Solutions}
  {f R : Field} {p : Pt}

def position (ρ : ℝ) (H Y D : Steps) : Steps := fun n => atLine ρ (H n) (Y n) (D n)

def limitPair (R : Field) (t : ℝ) : Pt :=
  (proj (liftLine eGauss) R t,deriv (proj (liftLine eGauss) R) t)

variable (e : Observation P c ρ y H Y Z E F R₀ η f R)
  (ht : Tendsto D atTop (𝓝 t))
include e ht

lemma projection :
    Tendsto (fun n => scale ρ ((√ρ)⁻¹*Z n)
      (g.pData (H n) (R₀ n) (F n) (E n) (position ρ H Y D n))) atTop (𝓝 (data R f η t)) := by
  have h := e.axis.weight e.center e.unit e.setup
  have hq := h.read e.wave.toBackground ht
  have hd := h.derivative e.wave e.unit ht
  have hv := (e.axis.tangent.weight e.center e.setup).read e.wave.toBackground ht
  have hk := (e.axis.hasDeriv e.center.small e.wave t).deriv
  rw [data,hk]
  refine (hq.prodMk_nhds (hd.sub ((e.parameter.const_mul 2).mul hv))).congr (fun n => ?_)
  have hr := e.unit
  change (scalar g ρ _ _ _ _ _,deriv (scalar g ρ _ _ _ _) _ -
    2*E n * scalar g ρ _ _ _ _ _) = _
  simp only [waves,axes,axis_speed (e.setup n) hr P,scalar_axis P (e.setup n) hr]
  simp only [axis,deriv_scalar P (e.setup n) hr (TubeLap.base (e.setup n)) (e.smooth n),
    scale,Geometry.pData,position]
  ext
  · simp only
    field_simp
    rw [sq_sqrt hr.le]
    ring
  simp only
  ring

lemma amplitude_limit (hξ : GaussianCutoff ξ) :
    Tendsto (fun n => scale ρ ((√ρ)⁻¹/mass)
      (gaussianPair g c ξ (H n) (R₀ n) (position ρ H Y D n))) atTop (𝓝 (limitPair R t)) := by
  have h := edge e.center e.lines e.unit e.value hξ
  have hq := h.read e.axis.bg ht
  have hd := h.derivative e.axis.ambient e.unit ht
  rw [limitPair,(h.hasDeriv e.center.small e.axis.ambient t).deriv]
  refine (hq.prodMk_nhds hd).congr (fun n => ?_)
  simp only [tests,axes,amplitude (e.setup n) e.unit hξ,amp_speed (e.setup n) e.unit hξ,
    scale,gaussianPair,position]

lemma gaussian_limit (hξ : GaussianCutoff ξ) :
    Tendsto (fun n => scale ρ (Z n/mass)
      (g.dataPair c ξ (H n) (F n) (position ρ H Y D n))) atTop (𝓝 (sectionData f t)) := by
  have h := edge e.center e.lines e.unit e.value hξ
  have hq := h.read e.wave.toBackground ht
  have hd := h.derivative e.wave e.unit ht
  have hv : slope (liftLine eGauss) f t = proj (liftLine eGauss) (dy f) t := by
    simp [ModeIntegral.slope,dy_line,proj]
  rw [hv] at hd
  refine (hq.prodMk_nhds hd).congr (fun n => ?_)
  simp only [tests,waves,reading (e.setup n) e.unit hξ P,read_speed (e.setup n) e.unit hξ P,
    scale,Geometry.dataPair,position]

end Tangential.ModeGaussian
