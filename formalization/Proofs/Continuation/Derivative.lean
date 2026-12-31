module
public import Proofs.Continuation.Reflection

/-! The differential with speed as an unknown. The projected graph
equation is a compact perturbation of the identity. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter Switching.Low
open scoped Topology
variable {c : Cells} {T : ℝ} (b : Frame c T) {x y : H T}

def axisDiff (x : H T) (u : ℝ) := fderiv ℝ (fun p => b.axisEq (u,p)) (1,x)

lemma axisDiff_at (x : H T) (u : ℝ) :
    HasFDerivAt (fun p => b.axisEq (u,p)) (b.axisDiff x u) (1,x) :=
  ((b.axisEq_analytic (u,1,x)).comp (f:=fun p => (u,p))
    (analyticAt_const.prod analyticAt_id)).differentiableAt.hasFDerivAt

lemma axisDiff_apply (x : H T) (u a : ℝ) (y : H T) :
    b.axisDiff x u (a,y) =
      (b.axisValue y,y-b.evenPart ((2:ℝ) • b.prod x y - (2*a) • b.angularOp x)) := by
  have hr : HasDerivAt (fun t : ℝ => 1+t*a) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add 1
  have hx : HasDerivAt (fun t : ℝ => x+t • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have hd := hr.prodMk hx
  have h := b.axisDiff_at x u
  have h' : HasFDerivAt (fun p => b.axisEq (u,p)) (b.axisDiff x u) (1+0*a,x+(0:ℝ) • y) := by
    simpa using h
  have hl := h'.comp_hasDerivAt (0:ℝ) hd
  have h1 := ((b.axisValue.hasFDerivAt.comp_hasDerivAt (0:ℝ) hx).sub_const u)
  have hp := (b.prod.hasFDerivAt.comp_hasDerivAt (0:ℝ) hx).clm_apply hx
  have ha := ((hr.pow 2).sub_const 1).smul (b.angularOp.hasFDerivAt.comp_hasDerivAt (0:ℝ) hx)
  have h2 := hx.sub (b.evenPart.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hp.sub ha))
  have he := hl.unique (h1.prodMk h2)
  simpa only [Pi.pow_apply,Function.comp_apply,zero_smul,zero_mul,add_zero,pow_one,one_pow,
    sub_self,zero_add,mul_one,show 2-1=1 by decide,Nat.cast_ofNat,b.prod_comm y x,← two_smul ℝ]
    using he

lemma axisDiff_compact (x : H T) (u : ℝ) :
    IsCompactOperator (fun q => q - b.axisDiff x u q) := by
  let p := ContinuousLinearMap.fst ℝ ℝ (H T)
  let q := ContinuousLinearMap.snd ℝ ℝ (H T)
  let k := (2:ℝ) • (b.prod x).comp q
  let m := (2:ℝ) • p.smulRight (b.angularOp x)
  have hk : IsCompactOperator k := ((b.prod_compact x).comp_clm q).smul (2:ℝ)
  have hm : IsCompactOperator m := by
    let l := (ContinuousLinearMap.id ℝ ℝ).smulRight (b.angularOp x)
    exact ((compact_from_finite l).comp_clm p).smul (2:ℝ)
  have hs : IsCompactOperator (b.evenPart.comp (k-m)) := (hk.sub hm).clm_comp b.evenPart
  have he : (fun z => z - b.axisDiff x u z) =
      ⇑((p-b.axisValue.comp q).prod (b.evenPart.comp (k-m))) := by
    funext ⟨a,y⟩
    rw [b.axisDiff_apply]
    apply Prod.ext
    · rfl
    change y-(y-_) = b.evenPart ((2:ℝ) • b.prod x y - (2:ℝ) • a • b.angularOp x)
    rw [sub_sub_cancel,smul_smul]
  rw [he]
  exact compact_pair (compact_to_finite _) hs

end Tangential.Galerkin.Frame
