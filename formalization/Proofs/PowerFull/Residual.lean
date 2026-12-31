module
public import Proofs.PowerFull.Parts

/-! Exact integral of the commutator over the square, with no boundary terms. -/
@[expose] public noncomputable section
namespace Tangential.PowerFull
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

open PowerForm ModeWeak
variable {W : Field}


def residual (ρ k : ℝ) (V r f w v : Field) (q : Line) (p : Pt) :=
  difference ρ k (V p) (r p^2) (divergence r f p) (tensor q q p)
    (dx (tensor q q) p) (dy (tensor q q) p)
    (f p) (dx f p) (dy f p) (w p) (v p) (dx v p) (dy v p)

lemma off (hq : Guard ρ T M q) (hp : p ∉ box ρ T) :
    residual ρ k V r f w v q p = 0 := by
  by_cases hx : p.1 ∈ span ρ T
  · have hy : p.2 ∉ span ρ T := fun hy => hp ⟨hx,hy⟩
    simp [residual,difference,dx_tensor,dy_tensor,tensor,
      (hq.off _ hy).self_of_nhds,first_off hq hy]
  simp [residual,difference,dx_tensor,dy_tensor,tensor,
    (hq.off _ hx).self_of_nhds,first_off hq hx]

lemma integral (b : Model c W R ρ k d) (hr : ContDiff ℝ ∞ r) (hq : Guard ρ T M q)
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w) (v : PowerForm.D) :
    b.A (cut hq hf) v - k*mass (cut hq hw) v =
      ∫ p in box ρ T, residual ρ k (Deformation.potential c W) r f w v q p := by
  have ht := tensor_test hq.reg hq.reg
  obtain ⟨hi,he⟩ := form_int b (cut hq hf) (cut hq hw) v
  obtain ⟨hj,hz⟩ := parts_zero hr hf (ht.1.mul (smooth v)) ht.2.1.mul_right
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hp => off hq hp)]
  have h : residual ρ k (Deformation.potential c W) r f w v q =
      fun p => formDiff c W ρ k (cut hq hf) (cut hq hw) v p -
        ρ^2 * byParts r f (tensor q q * v.val) p := by
    ext p
    have hχ := ht.1.differentiable (by simp)
    have hv := (smooth v).differentiable (by simp)
    have hu := hf.differentiable (by simp)
    simp only [residual,difference,formDiff,Deformation.pairing,jet,byParts,flux,
      show (cut hq hf).val = tensor q q * f from rfl,cut_apply hq hw,
      dx_mul hχ hu,dy_mul hχ hu,dx_mul hχ hv,dy_mul hχ hv,Pi.add_apply,Pi.mul_apply,sq]
  erw [h,integral_sub hi (hj.const_mul (ρ^2)),integral_const_mul,hz,mul_zero,sub_zero,he]

end Tangential.PowerFull
