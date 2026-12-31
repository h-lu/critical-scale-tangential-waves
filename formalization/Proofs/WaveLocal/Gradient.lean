module
public import Proofs.WaveLocal.Resolvent

/-! Tangential derivatives of both physical components of the gradient in mass. -/
@[expose] public noncomputable section
namespace Tangential.WaveLocal
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

variable (hs : IsOpen S) (h : Patch S c O) (hc : Cut O η)
include hs h hc

def fieldGraph (hs : IsOpen S) (h : Patch S c O) (hc : Cut O η) : H S →L[ℝ] V :=
  (localize hs h hc).comp (Wall.inverse S)
def rotated (a : SupField) (q : Pt) : V →L[ℝ] M :=
  q.1 • Flat.tangent a + q.2 • y

def gradD (hs : IsOpen S) (h : Patch S c O) (hc : Cut O η) (q : Pt) :
    H S →L[ℝ] M :=
  (rotated c.a q).comp (horizontal hs h hc) -
    q.1 • (Wall.mult (deriv (Flat.move c.a) 0)).comp (y.comp (fieldGraph hs h hc))

lemma gradient_deriv (q : Pt) (e : H S) :
    HasDerivAt (fun t => T t (rotated c.a q (fieldGraph hs h hc e)))
      (gradD hs h hc q e) 0 := by
  let w := fieldGraph hs h hc e
  let r := horizontal hs h hc e
  have hi : HasDerivAt (fun t => liftT t w) r 0 := by
    dsimp only [r]
    rw [horizontal,(derivative_map hs h hc).choose_spec]
    exact (ContDiff.differentiable (local_high hs h hc e) (by simp) 0).hasDerivAt
  have ha := (c.moving.differentiable (by simp) 0).hasDerivAt
  have hx := x.hasFDerivAt.comp_hasDerivAt 0 hi
  have hy := y.hasFDerivAt.comp_hasDerivAt 0 hi
  have hd := (Wall.mult.hasFDerivAt.comp_hasDerivAt 0 ha).clm_apply hy
  have ht := ((hx.sub hd).const_smul q.1).add (hy.const_smul q.2)
  simp only [Function.comp_apply,zero_shift,move_zero] at ht
  convert ht using 1
  · funext t
    simp only [rotated,add_apply,smul_apply,tangent_apply,map_add,map_smul,map_sub,x_shift,y_shift,
      T_mult,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Function.comp_apply,w]
  · change q.1 • (x r - Wall.mult c.a (y r)) + q.2 • y r -
      q.1 • Wall.mult (deriv (Flat.move c.a) 0) (y w) = _
    simp only [smul_sub,smul_add]
    abel

lemma rotated_ae {e : H S} (he : Rep (Wall.inverse S e) (jet u))
    (q : Pt) (hP : IsOpen P) (hp : ∀ p ∈ P, ∀ᶠ w in 𝓝 p, η w = 1) :
    ⇑(rotated c.a q (fieldGraph hs h hc e)) =ᵐ[μ (side P)]
      (Wall.coord (jet u) (c.axes.rot q)) ∘ c.φ := by
  let w := fieldGraph hs h hc e
  have hw : Rep w (chop η (c.lift (jet u))) := local_rep hs h hc he
  have ht := (Lp.coeFn_add (q.1 • Flat.tangent c.a w) (q.2 • y w)).trans
    (((Lp.coeFn_smul ..).trans ((Flat.tangent_ae c.a w).const_smul _)).add
      ((Lp.coeFn_smul ..).trans (hw.y.const_smul _)))
  refine EventuallyEq.trans (on_side P ht) ?_
  filter_upwards [on_side P hw.x,on_side P hw.y,ae_restrict_mem (side_open hP).measurableSet]
    with p hx hy hm
  obtain ⟨_,hx',hy'⟩ := chop_on (c.lift (jet u)) (hp p hm.2)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,hx,hy,hx',hy']
  change q.1 * (Shear.tan c.a (c.lift (jet u))) p +
    q.2 * (Wall.coord (jet u) c.axes.d ∘ c.φ) p = _
  rw [c.tan_lift,c.axes.split q]
  simp only [Wall.coord,Function.comp_apply,dot2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

end Tangential.WaveLocal
