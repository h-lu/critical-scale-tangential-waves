module
public import Proofs.ModeGaussian.Limit

/-! Exact scaling of the Gaussian observations, before and after tangential differentiation. -/
@[expose] public noncomputable section
namespace Tangential.ModeGaussian
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeScale ModeIntegral ModeAxis ModeTrack
open Wall.Blowup Reflection

variable {g : Geometry} {c : Cells} {h a ρ y s t L B η S : ℝ} {ξ : Line}
  {P : Wall.Layer.Patch g} {H Y Z E D : Steps} {Q : ℕ → Pt} {F R₀ : Solutions}
  {f R : Field} {p : Pt}

variable {r u : Field} {k : ℝ}

lemma deriv_read {G J : Line} (hρ : 0 < ρ) (y t : ℝ)
    (e : ∀ t, J t = ρ*k*G (atLine ρ h y t)) :
    deriv J t = k*(h*deriv G (atLine ρ h y t)) :=
by
  rw [funext e,deriv_const_mul_field]
  have ha := deriv_comp_mul_left (f:=fun s => G (y+s)) (c:=h/ρ) (x:=t)
  rw [deriv_comp_const_add] at ha
  simp only [atLine,div_eq_mul_inv,mul_assoc,smul_eq_mul] at ha ⊢
  rw [ha]
  field_simp

lemma project (hρ : 0 < ρ) (hξ : GaussianCutoff ξ) (b : Setup g h R)
    (c : Cells) (y : ℝ) (r : Field)
    (he : ∀ p, ρ⁻¹*p.1 ∈ ReflectLift.band h → u p = k*r (slot ρ h y p)) (t : ℝ) :
    proj (test g c ξ ρ h y) u t =
      ρ*(k/mass)*g.rGaussian c ξ h r (atLine ρ h y t) := by
  let z := atLine ρ h y t
  let G := fun s => ξ (√h*s) * exp (-3*(g.b c z)^2*s^2/5)*r (z,s)
  have hi := Measure.integral_comp_inv_smul volume G ρ
  simp only [Module.finrank_self,pow_one,abs_of_pos hρ,smul_eq_mul] at hi
  change (∫ s, u (s,t)*test g c ξ ρ h y (s,t)) = ρ*(k/mass) * ∫ s, G s
  rw [show ρ*(k/mass) * (∫ s, G s) = k/mass * ∫ s, G (ρ⁻¹*s) by rw [hi]; ring,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hs : ρ⁻¹*s ∈ ReflectLift.band h
  · dsimp only
    rw [he (s,t) hs]
    change k*r (z,ρ⁻¹*s)*(ξ (√h*(ρ⁻¹*s))*eGauss (g.b c z*(ρ⁻¹*s))) = _
    rw [eGauss,Egauss,mul_pow,← mul_assoc (-3:ℝ)]
    unfold G mass
    ring
  simp only [test,G,outside b.pos hξ hs,zero_mul,mul_zero]

end Tangential.ModeGaussian
