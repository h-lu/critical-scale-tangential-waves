module
public import Proofs.CylForm.System

/-! An asymmetric integration by parts on the periodic cylinder with no condition on the derivative at infinity. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l r : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

lemma boundary_test {p : Line} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hw : ContDiff ℝ 1 w) (ha : Allowed (some T) u) (hb : Allowed (some T) v)
    (hc : Allowed (some T) w) (hp : compactLine p) :
    (∫ x in region (some T), (dx (dx u - v) + dy w) x * tensor p 1 x) =
      (∫ x in region (some T), u x * tensor (deriv (deriv p)) 1 x) +
      (∫ x in region (some T), v x * tensor (deriv p) 1 x) := by
  have hq : testZ (some T) 1 := ⟨contDiff_const,fun _ => rfl⟩
  have hd : ContDiff ℝ 1 (dx u) := contDiff_dx hu (by decide)
  have he : ContDiff ℝ 1 (dx u - v) := hd.sub hv
  have ht := ha.dx.sub hb
  have hx := partial_x_test (partial_x_classical he) ht ht.dx hp hq
  have hy := partial_y_test (partial_y_classical hw) hc
    (hc.dy (hw.differentiable one_ne_zero)) hp hq
  have h₁ := partial_x_test (partial_x_classical (hu.of_le (by decide))) ha ha.dx hp.der hq
  simp only [Pi.add_apply,add_mul]
  rw [integral_add (tensor_int (contDiff_dx (m:=0) he (by decide)).continuous hp hq)
    (tensor_int (contDiff_dy (m:=0) hw (by decide)).continuous hp hq),hx,hy]
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (tensor_int hd.continuous hp.der hq)
    (tensor_int hv.continuous hp.der hq),h₁]
  simp [tensor]
  ring

lemma boundary (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (ha : Allowed (some T) u) (hb : Allowed (some T) v) (hc : Allowed (some T) w)
    (hi : IntegrableOn u (region (some T))) (hj : IntegrableOn v (region (some T)))
    (hk : IntegrableOn (dx (dx u - v) + dy w) (region (some T))) :
    (∫ x in region (some T), (dx (dx u - v) + dy w) x) = 0 := by
  have he := tensor_limit hk cutoff_lim (BoundedLimit.const 1)
  have hf := (tensor_limit hi cutoff_second_lim (BoundedLimit.const 1)).add
    (tensor_limit hj cutoff_der_lim (BoundedLimit.const 1))
  change Tendsto (fun n => ∫ x in region (some T), (dx (dx u - v) + dy w) x *
    tensor (cutoff n) 1 x) _ _ at he
  simp_rw [boundary_test hu hv hw ha hb hc (cutoff_compact _)] at he
  simpa using tendsto_nhds_unique he hf

end Tangential.CylForm
