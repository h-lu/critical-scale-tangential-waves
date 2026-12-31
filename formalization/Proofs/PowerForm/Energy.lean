module
public import Proofs.PowerForm.Mass

/-! Polarization, Green identity and diagonal of the frozen form on smooth tests. -/
@[expose] public noncomputable section
namespace Tangential.PowerForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest PowerSpace
open scoped RealInnerProductSpace

variable {c : Cells} {W V f g R : Field} {ρ k a b : ℝ} {p q : Line}

def energy (hV : Moderate V) : Form D :=
  mass.comp xMap xMap + mass.comp yMap yMap + mass.comp (multiply hV) LinearMap.id

def shifted (hV : Moderate V) (ρ k : ℝ) : Form D :=
  ρ^2 • energy hV + k • mass

lemma energy_apply (hV : Moderate V) (u v : D) :
    energy hV u v = mass (xMap u) (xMap v) + mass (yMap u) (yMap v) +
      mass (multiply hV u) v := rfl

lemma shifted_apply (hV : Moderate V) (ρ k : ℝ) (u v : D) :
    shifted hV ρ k u v = ρ^2 * energy hV u v + k * mass u v := rfl

lemma energy_symm (hV : Moderate V) (u v : D) : energy hV u v = energy hV v u := by
  have he : mass (multiply hV u) v = mass (multiply hV v) u := by
    change (∫ x, V x*u.val x*v.val x) = ∫ x, V x*v.val x*u.val x
    simp_rw [mul_right_comm _ (u.val _) (v.val _)]
  rw [energy_apply,energy_apply,mass_metric.symm (xMap u),mass_metric.symm (yMap u),he]

lemma energy_pair (hv : Moderate (potential c W)) (u v : D) :
    energy hv u v = ∫ x, pairing c W (jet u) v x := by
  have hx : Integrable (fun x => dx u x * dx v x) := (l2 (xMap u)).integrable_mul (l2 (xMap v))
  have hy : Integrable (fun x => dy u x * dy v x) := (l2 (yMap u)).integrable_mul (l2 (yMap v))
  have hz : Integrable (fun x => potential c W x * u.val x * v.val x) :=
    (l2 (multiply hv u)).integrable_mul (l2 v)
  simp only [pairing,jet]
  erw [integral_add (hx.add hy) hz,integral_add hx hy]
  rfl

lemma green (hv : Moderate (potential c W)) (u v : D) :
    energy hv u v = MovingTest.pair u (MovingTest.op (potential c W) v) :=
  (energy_pair hv u v).trans (pairing_eq (local_form u) hv (good v) (bounded v))

lemma energy_diag (hv : Moderate (potential c W)) (u : D) :
    energy hv u u = frozenQ c W (jet u) := by
  rw [energy_pair,Transverse.plane_E]
  simp only [Transverse.E,pairing,jet,sq,mul_assoc]

lemma shifted_diag (hv : Moderate (potential c W)) (ρ k : ℝ) (u : D) :
    shifted hv ρ k u u = ρ^2*frozenQ c W (jet u) + k*sqMass univ u := by
  rw [shifted_apply,energy_diag,mass_diag]

end Tangential.PowerForm
