module
public import Proofs.PhaseScale.Change

/-! Normal dilation of lifted fields and angular derivatives, including the Jacobian in the pairing. -/
@[expose] public noncomputable section
namespace Tangential.PhaseScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhasePath PhaseOrbit PhaseScalar PhaseSolve PhaseModel
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p q : Point} {m n : Point → ℝ} {u v w : Data} {x : Pt}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)

def stretchS (r : ℝ) (u : Field) : Field := fun z => u (r*z.1,z.2)

lemma pair_scale {f f' : Field} (hf : Continuous f) (hf' : Continuous f') (hr : 0 < r) :
    pair (some tau) (stretchS r f) (stretchS r f') = r⁻¹ * pair (some tau) f f' := by
  let σ : Pt → Pt := Prod.map (fun x => r*x) id
  have hsm : Measurable (fun x => r*x) := measurable_const.mul measurable_id
  have hs : Measurable σ := hsm.prodMap measurable_id
  have me : Measure.map σ (volume.restrict (region (some tau))) =
      ENNReal.ofReal r⁻¹ • volume.restrict (region (some tau)) := by
    have hm := Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
    simp only [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hr),smul_eq_mul] at hm
    rw [measure_region,show σ = Prod.map (fun x => r*x) (id : ℝ → ℝ) from rfl,
      ← Measure.map_prod_map _ _ hsm measurable_id,Measure.map_id,hm,Measure.prod_smul_left]
  have he := integral_map (μ:=volume.restrict (region (some tau))) hs.aemeasurable
    (hf.mul hf').aestronglyMeasurable
  rw [me,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at he
  exact he.symm

lemma wave_restore (g : Geometry) (u : Data) (p : Point) :
    wave (restore g u) p = length g p ^ 2 • stretchS (length g p) (wave u (down g p)) := by
  funext z
  simp only [wave,restore,down_sweep,stretchS,Pi.smul_apply,smul_eq_mul]
  rfl

lemma wave_normalize (g : Geometry) (u : Data) (p : Point) :
    wave (normalize g u) p = (length g p ^ 4)⁻¹ • stretchS (length g p)⁻¹ (wave u (up g p)) := by
  funext z
  simp only [wave,normalize,up_sweep,stretchS,Pi.smul_apply,smul_eq_mul]
  rfl

lemma profile_from_wave (u : Data) (p : Point) (s : ℝ) : wave u p (s,0) = u p s := by
  rw [wave,sweep_zero]

lemma normal_two (g : Geometry) (u : Data) (p : Point) (s : ℝ) :
    dn (dn (restore g u)) p s = length g p ^ 4 * dn (dn u) (down g p) (length g p*s) := by
  let r := length g p
  let f := u (down g p)
  have hd : dn (restore g u) p = fun s => r^2 * (r * deriv f (r*s)) := by
    funext s
    change deriv (fun t => r^2 * f (r*t)) s = _
    rw [deriv_const_mul_field,deriv_comp_mul_left]
    rfl
  change deriv (dn (restore g u) p) s = r^4 * deriv (deriv f) (r*s)
  rw [hd,deriv_const_mul_field,deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul]
  ring

lemma dy_stretchS (r : ℝ) (f : Field) : dy (stretchS r f) = stretchS r (dy f) := rfl

include hg
variable (hu : Family (unitBand g c) u) (hp : p ∈ band g c)
include hu hp

lemma angular_wave :
    wave (theta (restore g u)) p = length g p ^ 2 •
      stretchS (length g p) (wave (theta u) (down g p)) := by
  rw [← wave_y (stable g c) (restore_family hg hu) hp,wave_restore,dy_smul,
    dy_stretchS,wave_y (unit_domain hg c).stable hu (down_mem hp)]

lemma angular_two (s : ℝ) :
    theta (theta (restore g u)) p s = length g p ^ 2 *
      theta (theta u) (down g p) (length g p*s) := by
  rw [← profile_from_wave (theta (theta (restore g u))) p s,← wave_y (stable g c) (angular_family (restore_family hg hu)) hp,
    angular_wave hg hu hp,dy_smul,dy_stretchS,
    wave_y (unit_domain hg c).stable (angular_family hu) (down_mem hp)]
  simp only [Pi.smul_apply,smul_eq_mul,stretchS,profile_from_wave]

end Tangential.PhaseScale
