module
public import Proofs.StressIso.Estimate
public import Proofs.Action.Chain

/-! The augmented linearization on the fixed physical period, with the odd part left unchanged. -/
@[expose] public noncomputable section
namespace Tangential.StressGraph
open Set Filter MeasureTheory Galerkin
open scoped ContDiff Topology RealInnerProductSpace

variable {c : Cells} {T : ℝ} (b : Frame c T) (w : D T)

def moment (w : D T) := pair (some T) (dy w.val) (dy w.val)
def rateD (T : ℝ) := T⁻¹ • ContinuousLinearMap.fst ℝ ℝ (H T)
def stressForm := T⁻¹ • (moment w • rateD T -
  (2:ℝ) • (innerSL ℝ (b.angularOp (b.input w))).comp
    (b.R.comp (ContinuousLinearMap.snd ℝ ℝ (H T))))
def forcing :=
  (2:ℝ) • (b.prod (b.input w)).comp (ContinuousLinearMap.snd ℝ ℝ (H T)) +
    (2:ℝ) • (rateD T).smulRight (b.angularOp (b.input w))
def linear := (stressForm b w).prod (ContinuousLinearMap.snd ℝ ℝ (H T) -
    b.evenPart.comp (forcing b w))

lemma apply_linear (d : ℝ) (x : H T) :
    linear b w (d,x) =
    (T⁻¹ * (moment w * (T⁻¹*d) - 2 * ⟪b.angularOp (b.input w), b.R x⟫),
      x - b.evenPart ((2:ℝ) • b.prod (b.input w) x + (2*(T⁻¹*d)) • b.angularOp (b.input w))) := by
  rw [← smul_smul (2:ℝ) (T⁻¹*d)]
  rfl

lemma compact_linear : IsCompactOperator (fun z => z - linear b w z) := by
  let p := ContinuousLinearMap.fst ℝ ℝ (H T)
  let q := ContinuousLinearMap.snd ℝ ℝ (H T)
  have hk : IsCompactOperator ((2:ℝ) • (b.prod (b.input w)).comp q) :=
    ((b.prod_compact _).comp_clm q).smul (2:ℝ)
  have hm : IsCompactOperator ((2:ℝ) • (rateD T).smulRight (b.angularOp (b.input w))) := by
    let l := (ContinuousLinearMap.id ℝ ℝ).smulRight (b.angularOp (b.input w))
    exact ((compact_from_finite l).comp_clm (rateD T)).smul (2:ℝ)
  have he : (fun z => z - linear b w z) =
      ⇑((p - stressForm b w).prod (b.evenPart.comp (forcing b w))) := by
    funext z
    exact Prod.ext rfl (sub_sub_cancel z.2 (b.evenPart (forcing b w z)))
  rw [he]
  exact compact_pair (compact_to_finite _) ((hk.add hm).clm_comp b.evenPart)

lemma linear_fixed {x y : H T} {d s : ℝ} (hy : b.act .reverse y = y)
    (h : linear b w (d,x) = (s,y)) : b.act .reverse x = x := by
  have hh := congrArg Prod.snd h
  rw [apply_linear,Prod.snd,Prod.snd,sub_eq_iff_eq_add] at hh
  rw [hh,map_add,hy,b.evenPart_fixed]

lemma linear_even (hw : EvenZ w.val) {x : H T} (hx : b.act .reverse x = x) (d : ℝ) :
    linear b w (d,x) =
    (T⁻¹ * (moment w * (T⁻¹*d) - 2 * ⟪b.angularOp (b.input w), b.R x⟫),
      b.J (b.input w) x - (2*(T⁻¹*d)) • b.angularOp (b.input w)) := by
  have ht : b.act .reverse (b.input w) = b.input w := by
    rw [← b.even_iff,b.B_val]; exact hw
  rw [apply_linear,map_add,map_smul,map_smul,b.evenPart_prod ht hx,b.evenPart_angular ht,
    b.J_apply,sub_add_eq_sub_sub]

theorem unit (hw : AxisOrbit c w.val T) : IsUnit (linear b w) := by
  apply unit_of_compact_difference _ (compact_linear ..)
  rintro ⟨d,x⟩ h
  have hx := linear_fixed b w (x:=x) (d:=d) (s:=0) (map_zero _) h
  rw [linear_even b w hw.even hx,Prod.mk_eq_zero,sub_eq_zero] at h
  let a := -(T⁻¹*d)
  let f := (-2*a) • (⟨_,w.good.angular⟩ : D T)
  have hj : b.J (b.input w) x = D.embed f := by
    rw [h.2,b.angularOp_input,show 2*(T⁻¹*d) = -2*a by unfold a; ring]
    exact (map_smul D.embed _ _).symm
  have hv := b.jacobi_core w f hj
  have he := (b.even_iff _).mpr hx
  have hp : A c.upper (b.B x) = (2:ℝ) • (w.val*(b.B x : Field)) + (-2*a) • K w.val :=
    (b.J_classical w x f hj).2
  have hz := (mul_eq_zero.mp h.1).resolve_left (inv_ne_zero hw.least.1.ne')
  rw [real_inner_comm,b.angularOp_input,pair_of_ae (b.R_ae _) (D.ae _)] at hz
  change moment w * (T⁻¹*d) - 2 * pair (some T) (b.B x) (K w.val) = 0 at hz
  rw [k_pair b.pos hv w.good,moment] at hz
  have hs : c.signal (b.B x) 0 = 0 := by
    by_contra hs
    apply hw.pair_ne b.lines hv he hp hs
    unfold a
    linarith only [hz]
  obtain ⟨ha,h0⟩ := b.lines.fixed_value hw.cell hw.least hw.even hv he hp hs
  have hd := (mul_eq_zero.mp (neg_eq_zero.mp ha)).resolve_left (inv_ne_zero b.pos.ne')
  exact Prod.ext hd (b.B_injective (h0.trans (by simp)))

end Tangential.StressGraph
