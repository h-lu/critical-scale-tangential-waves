module
public import Proofs.PhaseFull
public import Proofs.Arc.Length
public import Proofs.CylSpectrum.Criteria

/-! The phase on the arclength cover and its exact return on the stretched circle. -/
@[expose] public noncomputable section
namespace Tangential.CylPath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

structure Path (d : Built g c A I₀) (h ρ I : ℝ) : Prop where
  valid : d.Valid h
  slope : ρ ∈ Icc (0:ℝ) 1
  act : I ∈ Icc 0 I₀

structure Circuit (d : Built g c A I₀) (h ρ I : ℝ) (n : ℕ) : Prop extends Path d h ρ I where
  wind : 1 ≤ n
  close : d.approx.Dpath g h ρ I = tau*n*h

lemma of_along (hv : d.Valid h) (hr : ρ ∈ Icc (0:ℝ) 1)
    (he : d.approx.Along g I₀ P h ρ n I) : Circuit d h ρ I n :=
  ⟨⟨hv,hr,(Real.rpow_pos_of_pos hv.1 P).le.trans he.2.1.1,he.2.1.2⟩,he.1,he.2.2⟩

def rate (d : Built g c A I₀) (h ρ I y : ℝ) := d.K h (ρ,y,I)

def phase (d : Built g c A I₀) (h ρ I δ t : ℝ) :=
  d.approx.tPath h ρ I (h*t) + δ

lemma phase_eq (d : Built g c A I₀) (h ρ I δ t : ℝ) :
    phase d h ρ I δ t = Arc.length (rate d h ρ I) (h*t) / h + δ := rfl

lemma phase_zero (d : Built g c A I₀) (h ρ I δ : ℝ) : phase d h ρ I δ 0 = δ := by
  rw [phase_eq,mul_zero,Arc.length_zero,zero_div,zero_add]

lemma slide (g : Geometry) (hh : 0 < h) (t : ℝ) :
    h * (t + g.ell/h) = h*t + g.ell := by rw [mul_add,mul_div_cancel₀ _ hh.ne']

namespace Path
variable (u : Path d h ρ I)
include u

lemma pos : 0 < h := u.valid.1
lemma length : 0 < g.ell/h := div_pos d.geo.length u.pos
lemma rate_smooth : ContDiff ℝ ∞ (rate d h ρ I) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  exact (d.speed.smooth 0 u.pos (show (ρ,y,I) ∈ kRange I₀ from ⟨u.slope,u.act⟩)).comp y
    (f:=fun y => (ρ,y,I)) (by fun_prop)

lemma derivative (δ t : ℝ) :
    HasDerivAt (phase d h ρ I δ) (rate d h ρ I (h*t)) t := by
  have he := (((Arc.length_der u.rate_smooth.continuous (h*t)).comp t
    ((hasDerivAt_id' t).const_mul h)).div_const h).add_const δ
  rw [mul_one,mul_div_cancel_right₀ _ u.pos.ne'] at he
  exact he

lemma smooth (δ : ℝ) : ContDiff ℝ ∞ (phase d h ρ I δ) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (u.derivative δ t).differentiableAt,by
    rw [show deriv (phase d h ρ I δ) = _ from funext fun t => (u.derivative δ t).deriv]
    exact u.rate_smooth.comp (f:=fun t => h*t) (by fun_prop)⟩

lemma point (δ : ℝ) (x : Pt) : d.approx.longPoint h ρ I δ x ∈ wRange I₀ :=
  ⟨u.slope,(PhaseDisk.act_eq u.act.1 _).trans_le u.act.2⟩

lemma long_smooth : ContDiff ℝ ∞ (fun z : ℝ × Pt => d.approx.longPoint h ρ I z.1 z.2) := by
  have ht : ContDiff ℝ ∞ (fun z : ℝ × Pt => phase d h ρ I 0 z.2.2) :=
    (u.smooth 0).comp (f:=fun z : ℝ × Pt => z.2.2) (by fun_prop)
  simp only [phase,add_zero] at ht
  have hu := ht.add (contDiff_fst (F:=Pt))
  exact contDiff_const.prodMk ((contDiff_const.mul (by fun_prop :
    ContDiff ℝ ∞ (fun z : ℝ × Pt => z.2.2))).prodMk ((by fun_prop :
      ContDiff ℝ ∞ (fun z : ℝ × Pt => z.2.1)).prodMk
        ((contDiff_const (c:=√(2*I))).smul (hu.cos.prodMk hu.sin))))

end Path

lemma circle (I : ℝ) : Function.Periodic (polar I) tau :=
  fun t => by simp only [polar,tau,Real.cos_add_two_pi,Real.sin_add_two_pi]

namespace Circuit
variable (u : Circuit d h ρ I n)
include u

lemma increment (δ t : ℝ) :
    phase d h ρ I δ (t+g.ell/h) = phase d h ρ I δ t + n*tau := by
  have hp : Function.Periodic (rate d h ρ I) g.ell := fun y => d.periodK _ _ _ _
  have he : Arc.length (rate d h ρ I) g.ell = tau*n*h := u.close
  rw [phase_eq,phase_eq,slide g u.pos,Arc.length_shift u.rate_smooth.continuous hp,he,
    add_div,mul_div_cancel_right₀ _ u.pos.ne']
  ring

lemma periodic (δ : ℝ) (x : Pt) :
    d.approx.longPoint h ρ I δ (x.1,x.2+g.ell/h) =
      (ρ,h*x.2+g.ell,x.1,polar I (phase d h ρ I δ x.2)) := by
  change (ρ,h*(x.2+g.ell/h),x.1,polar I (phase d h ρ I δ (x.2+g.ell/h))) = _
  rw [slide g u.pos,u.increment,(circle I).nat_mul n]

end Circuit

end Tangential.CylPath
