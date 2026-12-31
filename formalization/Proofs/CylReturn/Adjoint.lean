module
public import Proofs.CylReturn.Cycle

/-! The formal adjoint of the two transport equations as a pair of genuine longitudinal tests. -/
@[expose] public noncomputable section
namespace Tangential.CylReturn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {p q k : Line} {B C D T l e : ℝ} {v : Pt}


def F (d : Built g c A I₀) (h ρ I δ : ℝ) (v : Pt) :=
  (met d h ρ)⁻¹ * E d h ρ I δ v

def K (d : Built g c A I₀) (h ρ I : ℝ) (v : Pt) := v.1 • twist d h ρ I

def read (d : Built g c A I₀) (h ρ I δ : ℝ) (v : Pt) (q : Line) :=
  transverse q * probe d h ρ I δ v + transverse (deriv q) * F d h ρ I δ v

lemma K_r : K d h ρ I er = twist d h ρ I := one_smul ℝ _
lemma K_t : K d h ρ I et = 0 := zero_smul ℝ _
lemma K_cycle (z : CylPath.Path d h ρ I) (v : Pt) :
    Cycle (g.ell/h) (K d h ρ I v) := (twist_cycle z).scale _

lemma read_zero : read d h ρ I δ v 0 = 0 := by
  have he : transverse 0 = 0 := rfl
  simp only [read,deriv_zero,he,zero_mul,add_zero]

lemma read_flux (z : Circuit d h ρ I n) (S : CylForm.System c (g.ell/h)
    (met d h ρ) (pot d h ρ I δ)) (hq : Cycle (g.ell/h) q) (v : Pt) :
    (met d h ρ)⁻¹ * dy (transverse q * E d h ρ I δ v) =
      transverse q * J d h ρ I δ v + transverse (deriv q) * F d h ρ I δ v -
        transverse (q * K d h ρ I v) * F d h ρ I δ et := by
  rw [dy_mul hq.smooth.diff (E_period z δ v).diff,dy_transverse]
  funext x
  simp only [F,K,Pi.mul_apply,Pi.smul_apply,Pi.inv_apply,Pi.add_apply,Pi.sub_apply,
    smul_eq_mul,transverse,value_d z.toPath]
  have hm := (S.pos x).ne'
  field_simp
  ring

lemma normal (z : Circuit d h ρ I n) (hq : Cycle (g.ell/h) q) (v : Pt) :
    dx (met d h ρ * dx (transverse q * E d h ρ I δ v)) =
      transverse q * dx (met d h ρ * dx (E d h ρ I δ v)) := by
  have ht := E_period z δ v
  rw [dx_mul hq.smooth.diff ht.diff,dx_transverse,zero_mul,zero_add,
    mul_left_comm,dx_mul hq.smooth.diff ((met_smooth d z.pos ρ).mul ht.first).diff,
    dx_transverse,zero_mul,zero_add]

lemma operator (z : Circuit d h ρ I n) (hd : Regular d h)
    (S : CylForm.System c (g.ell/h) (met d h ρ) (pot d h ρ I δ))
    (hq : Cycle (g.ell/h) q) (v : Pt) :
    S.L (transverse q * E d h ρ I δ v) =
      (transverse q * error d h ρ I δ v - read d h ρ I δ v (deriv q) +
       read d h ρ I δ et (q * K d h ρ I v)) +
      S.offset • (met d h ρ * (transverse q * E d h ρ I δ v)) := by
  have hf (v) : Smooth (g.ell/h) (F d h ρ I δ v) := S.smooth_inv.mul (E_period z δ v)
  have ha := hq.smooth.mul (J_period z δ v)
  have hb := hq.der.smooth.mul (hf v)
  have hc := hq.mul (K_cycle z.toPath v)
  rw [CylForm.System.L,normal z hq,read_flux z S hq,
    dy_sub (ha.diff.add hb.diff) (hc.smooth.mul (hf et)).diff,dy_add ha.diff hb.diff,
    dy_mul hq.smooth.diff (J_period z δ v).diff,dy_mul hq.der.smooth.diff (hf v).diff,
    dy_mul hc.smooth.diff (hf et).diff,dy_transverse,dy_transverse,dy_transverse]
  funext x
  simp only [read,probe,F,K,CylForm.System.Z,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,
    Pi.mul_apply,Pi.smul_apply,smul_eq_mul,momentum_d z.toPath hd,transverse]
  ring

end Tangential.CylReturn
