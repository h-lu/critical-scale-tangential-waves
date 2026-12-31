module
public import Proofs.Small.InverseBound

/-! Fredholm alternative on the closed space of the two parity
classes and one real scalar. -/
public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart
open scoped RealInnerProductSpace
variable {c : Cells} (b : Frame c tau) {t : ℝ}

lemma linear_compact (t : ℝ) : ∃ k : Triple →L[ℝ] Triple, IsCompactOperator k ∧
    ∀ x, k x = diag b t x-linear b t x := by
  let u := ContinuousLinearMap.fst ℝ Space (Space × ℝ)
  let v := (ContinuousLinearMap.fst ℝ Space ℝ).comp (ContinuousLinearMap.snd ℝ Space (Space × ℝ))
  let z := (ContinuousLinearMap.snd ℝ Space ℝ).comp (ContinuousLinearMap.snd ℝ Space (Space × ℝ))
  let a := b.prod (X b t)
  let d := b.prod (Y b t)
  let l := (2:ℝ) • (a.comp u) + (2*t) • (d.comp v) - z.smulRight (b.angularOp (X b t))
  let m := (2:ℝ) • (a.comp v) + (2:ℝ) • (d.comp u) - z.smulRight (b.angularOp (Y b t))
  let n := z - (innerSL ℝ (b.R (G b))).comp (b.R.comp v)
  have hz (y : Space) : IsCompactOperator (z.smulRight y) :=
    (compact_to_finite z).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight y)
  have hl : IsCompactOperator l := (((b.prod_compact (X b t)).comp_clm u).smul (2:ℝ) |>.add
    (((b.prod_compact (Y b t)).comp_clm v).smul (2*t))).sub (hz _)
  have hm : IsCompactOperator m := (((b.prod_compact (X b t)).comp_clm v).smul (2:ℝ) |>.add
    (((b.prod_compact (Y b t)).comp_clm u).smul (2:ℝ))).sub (hz _)
  refine ⟨l.prod (m.prod n),compact_pair hl (compact_pair hm (compact_to_finite n)),fun x => ?_⟩
  apply Prod.ext
  · change (2:ℝ) • a x.1 + (2*t) • d x.2.1 - x.2.2 • b.angularOp (X b t) =
      mainOp b (chart.freq t) x.1 - lin₁ b t x
    rw [lin₁,curP,P_apply]
    unfold a d
    abel
  apply Prod.ext
  · change (2:ℝ) • a x.2.1 + (2:ℝ) • d x.1 - x.2.2 • b.angularOp (Y b t) =
      mainOp b (chart.freq t) x.2.1 - lin₂ b t x
    rw [lin₂,curP,P_apply]
    unfold a d
    abel
  exact congrArg (x.2.2-·) (real_inner_comm (b.R x.2.1) (b.R (G b)))

lemma linear_iso (ht : t ∈ seg) : ∃ e : Triple ≃L[ℝ] Triple, ∀ x, e x = diag b t x := by
  have ha : 1 ≤ chart.freq t := by linarith only [(freq_range ht).1]
  let u := principalIso b ha
  refine ⟨u.prodCongr (u.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)),fun x => ?_⟩
  simp only [u,ContinuousLinearEquiv.prodCongr_apply,ContinuousLinearEquiv.refl_apply,
    principal_eq,diag]

lemma diag_iff (ht : t ∈ seg) (x : Triple) : diag b t x ∈ good b ↔ x ∈ good b := by
  have ha : 1 ≤ chart.freq t := by linarith only [(freq_range ht).1]
  rw [mem_good,mem_good]
  exact ⟨fun h => ⟨main_of_mem ha h.1,main_of_mem ha h.2⟩,
    fun h => ⟨main_mem _ h.1,main_mem _ h.2⟩⟩

theorem solve (ht : t ∈ seg) {f : Triple} (hf : f ∈ good b) :
    ∃ x ∈ good b, linear b t x = f := by
  obtain ⟨e,he⟩ := linear_iso b ht
  obtain ⟨k,hk,hk'⟩ := linear_compact b t
  let A := e.symm.toContinuousLinearMap.comp k
  have hA (x : Triple) : e (x-A x) = linear b t x := by
    rw [map_sub,show e (A x) = k x from e.apply_symm_apply _,hk',he,sub_sub_cancel]
  have hm (x : Triple) : e x ∈ good b ↔ x ∈ good b := by rw [he,diag_iff b ht]
  have hi : ∀ x ∈ good b, A x ∈ good b := by
    intro x hx
    rw [← hm,show e (A x) = k x from e.apply_symm_apply _,hk']
    exact (good b).sub_mem ((diag_iff b ht x).mpr hx) (linear_mem b t hx)
  let L := ContinuousLinearMap.id ℝ (good b) - A.restrict hi
  have hL (x : good b) : e (L x) = linear b t x := hA x
  have : CompleteSpace (good b) := (closed_good b).completeSpace_coe
  have hu : IsUnit L := by
    apply unit_of_compact_difference
    · have h₀ : IsCompactOperator A := hk.clm_comp e.symm.toContinuousLinearMap
      rw [show (fun x => x - L x) = ⇑(A.restrict hi) from funext fun x =>
        sub_sub_cancel x (A.restrict hi x)]
      exact IsCompactOperator.restrict (f:=A.toLinearMap) h₀ hi (closed_good b)
    intro x hx
    apply Subtype.ext
    exact lin_inj ht x.property ((hL x).symm.trans (by rw [hx,Submodule.coe_zero,map_zero]))
  have hy : e.symm f ∈ good b := (hm _).mp (by rw [e.apply_symm_apply]; exact hf)
  obtain ⟨x,hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2 ⟨_,hy⟩
  exact ⟨x,x.property,(hL x).symm.trans (by rw [hx]; exact e.apply_symm_apply _)⟩

end Tangential.Small
