module
public import Proofs.Normal.Bootstrap

public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {O : Set Pt} {u : V} {a : SupField} {f g k q : M} {F Q : Field}

lemma on_side (O : Set Pt) {P : Pt → Prop} (h : ∀ᵐ p ∂μ D, P p) : ∀ᵐ p ∂μ (side O), P p :=
  ae_restrict_of_ae_restrict_of_subset inter_subset_left h

lemma weak_side {e : Pt} (hO : IsOpen O) (h : W opened e F Q) :
    W (side_open hO) e F Q := h.mono (show side O ⊆ D from inter_subset_left)

lemma horizontal_ae (hO : IsOpen O) (hr : R f) (he : ⇑f =ᵐ[μ (side O)] F)
    (hh : Horizontal O 0 F) : ⇑(Xd f) =ᵐ[μ (side O)] dx F :=
  ((weak_side hO (weak_of_deriv hr.der.zero)).congr_ae he).ae_eq (hh.weak hO)

lemma Rich.start (h : Rich u) (O : Set Pt) : Horizontal O 0 (read u) :=
  horiz_of_move (contDiff_infty.mpr fun n => (h (n+1)).uniform)

lemma Rich.x_ae (h : Rich u) (hO : IsOpen O) :
    ⇑(x u) =ᵐ[μ (side O)] dx (read u) :=
  ((weak_side hO (weak_of_deriv (der_val u).zero)).congr_ae
    (on_side O (h 1).read)).ae_eq ((h.start O).weak hO)

lemma tangent_ae (a : SupField) (u : V) :
    ⇑(Flat.tangent a u) =ᵐ[μ D] ⇑(x u) - (a : Field)*⇑(y u) :=
  (Lp.coeFn_sub ..).trans (EventuallyEq.rfl.sub (mult_ae a (y u)))

lemma normal_ae (a : SupField) (u : V) (k : M) :
    ⇑(normal a u k) =ᵐ[μ D] ⇑(y u) - (a : Field)*⇑(Flat.tangent a u) - ⇑k :=
  (Lp.coeFn_sub ..).trans (((Lp.coeFn_sub ..).trans
    (EventuallyEq.rfl.sub (mult_ae a (Flat.tangent a u)))).sub EventuallyEq.rfl)

lemma Rich.y_ae (h : Rich u) (hO : IsOpen O) (hk : ⇑k =ᵐ[μ (side O)] (0 : Field))
    (hq : ⇑(normal a u k) =ᵐ[μ D] Q) :
    ⇑(y u) =ᵐ[μ (side O)] vertical a (read u) Q := by
  filter_upwards [on_side O (hq.symm.trans (normal_ae a u k)),on_side O (tangent_ae a u),
    h.x_ae hO,hk] with p hp ht hx hz
  simp only [vertical,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.inv_apply,Pi.one_apply,
    Pi.zero_apply,ht,hz,hx] at *
  rw [hp]
  have hd : 1+a p*a p ≠ 0 := by nlinarith [sq_nonneg (a p)]
  field_simp
  ring

lemma Rich.along_ae (h : Rich u) (hO : IsOpen O) (hg : ⇑g =ᵐ[μ (side O)] (0 : Field))
    (hk : ⇑k =ᵐ[μ (side O)] (0 : Field)) (hq : ⇑(normal a u k) =ᵐ[μ D] Q) :
    ⇑(Flat.tangent a u-g) =ᵐ[μ (side O)] along a (read u) Q := by
  filter_upwards [on_side O (Lp.coeFn_sub (Flat.tangent a u) g),on_side O (tangent_ae a u),
    h.x_ae hO,h.y_ae hO hk hq,hg] with p hp ht hx hy hz
  simp only [hp,ht,Pi.sub_apply,Pi.mul_apply,hx,hy,hz,Pi.zero_apply,sub_zero,along]

end Tangential.Wall.Flat
