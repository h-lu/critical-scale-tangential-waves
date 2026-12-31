module
public import Proofs.CylBase.Diagonal

/-! The principal coefficients of the extended metric are small perturbations in graph norm. -/
@[expose] public noncomputable section
namespace Tangential.CylBase
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {d e j k₁ : SupField}

def term (b : Frame c T) (i : Fin 7) (d : SupField) : H T →L[ℝ] H T :=
  (Wall.mult d).comp (b.component i)

def change (b : Frame c T) (d e j k₁ : SupField) :=
  term b 3 d + term b 5 e + term b 1 j + term b 2 k₁

def op (b : Frame c T) (d e j k₁ m : SupField) := diagonal b m - change b d e j k₁

lemma component (b : Frame c T) (i : Fin 7) (x : H T) : ‖b.component i x‖ ≤ 4*‖x‖ :=
  b.input_dense.induction_on (p:=fun x => ‖b.component i x‖ ≤ 4*‖x‖) x
    (isClosed_le (by fun_prop) (by fun_prop)) (fun u => by
      rw [b.component_input]
      exact b.component_bound i u)

lemma term_bound (b : Frame c T) (i : Fin 7) (d : SupField) : ‖term b i d‖ ≤ 4*‖d‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have hh := (Wall.mult_norm d (b.component i x)).trans
    (mul_le_mul_of_nonneg_left (component b i x) (norm_nonneg d))
  exact hh.trans_eq (by ring)

lemma change_bound (b : Frame c T) (hd : ‖d‖ ≤ r) (he : ‖e‖ ≤ r)
    (hj : ‖j‖ ≤ r) (hk : ‖k₁‖ ≤ r) :
    ‖change b d e j k₁‖ ≤ 16*r := by
  unfold change
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..)
    (term_bound b 2 k₁)).trans ((add_le_add
      (add_le_add (norm_add_le ..) (term_bound b 1 j)) le_rfl).trans ?_))
  linarith only [term_bound b 3 d,term_bound b 5 e,hd,he,hj,hk]

theorem op_unit (b : Frame c T) (ha : 0 < a) (hm : lower c a m)
    (hC : ‖m‖ ≤ C) (hd : ‖d‖ ≤ r) (he : ‖e‖ ≤ r) (hj : ‖j‖ ≤ r) (hk : ‖k₁‖ ≤ r)
    (hr : (1+C*a⁻¹)*(16*r) < 1) : IsUnit (op b d e j k₁ m) := by
  have hc := (norm_nonneg _).trans hC
  have hp : 0 ≤ 1+C*a⁻¹ := by positivity
  apply nearby (invertible b ha hm) hp (bound b ha hm hC)
  rw [op,sub_sub_cancel]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (change_bound b hd he hj hk) hp) hr

def expression (c : Cells) (d e j k₁ m : SupField) (f : Field) : Field :=
  A c.upper f + (m:Field) * (liftLine c.upper * f) -
    ((d:Field) * dx (dx f) + (e:Field) * dy (dy f) + (j:Field) * dx f + (k₁:Field) * dy f)

lemma term_ae (b : Frame c T) (i : Fin 7) (d : SupField) (f : D T) :
    ⇑(term b i d (b.input f)) =ᵐ[volume.restrict (region (some T))] (d:Field)*graphData f.val i :=
  Wall.mult_rep d (b.graph_ae f i)

lemma op_ae (b : Frame c T) (d e j k₁ m : SupField) (f : D T) :
    ⇑(op b d e j k₁ m (b.input f)) =ᵐ[volume.restrict (region (some T))]
      expression c d e j k₁ m f.val :=
  (Lp.coeFn_sub ..).trans (((Lp.coeFn_add ..).trans
    ((b.input_ae f).add (Wall.mult_rep m (weight_ae b f)))).sub
      ((Lp.coeFn_add ..).trans (((Lp.coeFn_add ..).trans (((Lp.coeFn_add ..).trans
        ((term_ae b 3 d f).add (term_ae b 5 e f))).add (term_ae b 1 j f))).add
        (term_ae b 2 k₁ f))))

end Tangential.CylBase
