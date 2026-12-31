module
public import Proofs.PowerFull.Error

/-! Two integral identities for the residual of a cut-off wave. -/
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


def byParts (r f v : Field) (p : Pt) :=
  divergence r f p * v p + flux r f p * dx v p + dy f p * dy v p

lemma parts_zero (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    Integrable (byParts r f v) ∧ (∫ p, byParts r f v p) = 0 := by
  have hi := int_product_test (smooth_div hr hf).continuous hv.continuous hk
  have hj := int_product_test (smooth_flux hr hf).continuous (dx_smooth hv).continuous
    (Trace.compact_x (hv.of_le (by simp)) hk)
  have hl := int_product_test (dy_smooth hf).continuous (dy_smooth hv).continuous
    (Trace.compact_y (hv.of_le (by simp)) hk)
  refine ⟨(hi.add hj).add hl,?_⟩
  unfold byParts
  erw [integral_add (hi.add hj) hl,integral_add hi hj,ModeWeak.parts hr hf hv hk]
  ring

def formDiff (c : Cells) (W : Field) (ρ k : ℝ) (u w v : PowerForm.D) (p : Pt) :=
  ρ^2 * Deformation.pairing c W (jet u) v p + k*(u.val p*v.val p) - k*(w.val p*v.val p)

lemma form_int (b : Model c W R ρ k d) (u w v : PowerForm.D) :
    Integrable (formDiff c W ρ k u w v) ∧
    (∫ p, formDiff c W ρ k u w v p) = b.A u v - k*mass w v := by
  have hi : Integrable (Deformation.pairing c W (jet u) v) :=
    (((l2 (xMap u)).integrable_mul (l2 (xMap v))).add
      ((l2 (yMap u)).integrable_mul (l2 (yMap v)))).add
        ((l2 (multiply b.moderate u)).integrable_mul (l2 v))
  have hj : Integrable (fun p => u.val p*v.val p) := (l2 u).integrable_mul (l2 v)
  have hl : Integrable (fun p => w.val p*v.val p) := (l2 w).integrable_mul (l2 v)
  refine ⟨((hi.const_mul _).add (hj.const_mul _)).sub (hl.const_mul _),?_⟩
  unfold formDiff
  erw [integral_sub ((hi.const_mul (ρ^2)).add (hj.const_mul k)) (hl.const_mul k),
    integral_add (hi.const_mul _) (hj.const_mul _)]
  rw [integral_const_mul,integral_const_mul,integral_const_mul,Model.A,shifted_apply,
    energy_pair,mass_apply,mass_apply]

end Tangential.PowerFull
