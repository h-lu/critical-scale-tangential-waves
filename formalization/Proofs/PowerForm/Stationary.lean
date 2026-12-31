module
public import Proofs.PowerForm.Scalar

/-! Both stationary line cells reduce to an invariant scalar space and a strictly positive transverse complement. -/
@[expose] public noncomputable section
namespace Tangential.PowerForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest PowerSpace
open scoped RealInnerProductSpace

variable {c : Cells} {W V f g R : Field} {ρ k a b : ℝ} {p q : Line}

open GrowingLine GrowingAxis

lemma axis_eigen {V φ : Line} (hc : c.Lines) (hv : MatchedLine V)
    (hu : Confines V) (hs : LineSpectrum V a φ) :
    MovingTest.op (liftLine (fieldV c V)) (liftLine (axis c φ)) =
      (a/c.v₀) • liftLine (axis c φ) := by
  obtain ⟨l,r,_,_,hl,_,he,_,hm,_⟩ := hs
  have h1 := hm 1 le_rfl
  rw [hl,he] at h1
  have he := normal_mode hc hv hu h1.1
  rw [MovingTest.op,lap_line]
  ext x
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,liftLine]
  linarith only [he.eq x.1]

lemma line_op (hr : Good R) (h₁ : dy R = 0) (h₂ : MovingTest.op V R = b • R)
    (hp : compactLine p) :
    ∃ q, compactLine q ∧ MovingTest.op V (transverse p*R) = transverse q * R := by
  refine ⟨b • p - deriv (deriv p),
    ⟨(hp.1.const_smul b).sub hp.der.der.1,
      (hp.2.smul_left (f:=fun _ => b)).sub hp.der.der.2⟩,?_⟩
  rw [op_cut V hr hp,h₁,h₂]
  ext x
  simp only [transverse,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    Pi.add_apply,Pi.zero_apply]
  ring

variable {d : ℝ}
namespace Model
variable (e : Model c W R ρ k d)

lemma reduce_axis (h₁ : dy R = 0) (h₂ : MovingTest.op (potential c W) R = b • R)
    {u : D} (hp : Perp mass (scalar R) u) : Perp e.A (scalar R) u := by
  rintro v ⟨p,hv,he⟩
  obtain ⟨q,hq,h⟩ := line_op e.rapid h₁ h₂ hv
  have hz : energy e.moderate u v = 0 := by
    rw [green,he,h]
    exact hp _ (scalar_pure e.rapid hq)
  rw [A,shifted_apply,hz,hp _ ⟨p,hv,he⟩,mul_zero,mul_zero,add_zero]

theorem stationary (h : dy R = 0) (he : MovingTest.op (potential c W) R = b • R) :
    Ready mass e.A k d (scalar R) := by
  obtain ⟨g,hg,hw⟩ := WholeGap.orthogonal e.planar
  let a := min ((k+d)/2) (ρ^2*g+k)
  have hk := e.gap
  have ha : k < a := lt_min (by linarith only [hk])
    (lt_add_of_pos_left _ (mul_pos (sq_pos_of_pos e.pos) hg))
  have hd : a < d := (min_le_left _ _).trans_lt (by linarith only [hk])
  refine invariant mass_metric e.metric e.dominates e.shift ha hd
    ⟨projection e.rapid e.axis.2.2.1,fun u hp => ⟨e.reduce_axis h he hp,?_⟩⟩
  have hz := orthogonal e.rapid e.axis.2.2.1 hp
  have hm := hw W R e.matched e.axis _ (form u) (Eventually.of_forall fun z => congrFun hz z)
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (mass_metric.nonneg _)) ?_
  rw [A,shifted_diag,mass_diag]
  change g * sqMass univ u ≤ _ at hm
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg ρ)]

theorem lines (hw : W = 0 ∨ W = liftLine c.w₀) : Ready mass e.A k d (scalar R) := by
  have hc := e.planar.1
  rcases hw with h|h
  · have he : R = liftLine (GrowingAxis.axis c c.φplus) := e.axis.2.2.2.2.1 h
    apply e.stationary (b:=c.μ^2/c.v₀)
    · rw [he,dy_line]
    rw [h,zero_potential,he]
    exact axis_eigen hc hc.1 hc.isUpper.confines hc.upper_spectrum
  have he : R = liftLine (GrowingAxis.axis c c.φ) := e.axis.2.2.2.2.2.1 h
  apply e.stationary (b:=(-c.a)/c.v₀)
  · rw [he,dy_line]
  rw [h,lower_potential,he]
  exact axis_eigen hc hc.2.1 hc.lower_confines hc.lower_spectrum

end Model

end Tangential.PowerForm
