module
public import Proofs.MomentSize.Converge

/-! Convergence of all fixed-profile moments from strong physical mass convergence. -/
@[expose] public noncomputable section
namespace Tangential.MomentSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall TubeMoment Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η y : ℝ} {R r f u v : Field} {b : Setup g h R}
  {x : H g.Ω} {q : Line}

variable {T : ℝ} {p l : Line} {F G : ℕ → Line} {A : ℕ → ℝ}


lemma Converges.sub (hp : Converges T F p) (hq : Converges T G q) :
    Converges T (fun i => F i - G i) (p-q) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using
    hp.add (hq.smul (tendsto_const_nhds (x:=(-1:ℝ))))

lemma Converges.mix (hp : Converges T F p) (hq : Converges T G q)
    (ha : Tendsto A atTop (𝓝 a)) :
    Converges T (fun i => TubeWeak.mix (A i) (F i) (G i)) (TubeWeak.mix a p q) :=
  (hp.smul (PairLimit.left_limit ha)).add (hq.smul (PairLimit.right_limit ha))

structure Strong (g : Geometry) (U : ℕ → Field) (f : Field) : Prop where
  terms : ∀ i, Regular g (U i)
  limit : Regular g f
  small : Tendsto (fun i => sqMass g.Ω (U i - f)) atTop (𝓝 0)

variable {U : ℕ → Field} {Z : ℕ → H g.Ω}

lemma strong_of_ae (hU : ∀ i, Regular g (U i)) (hf : Regular g f)
    (hZ : ∀ i, ⇑(Z i) =ᵐ[μ g.Ω] U i) (hx : ⇑x =ᵐ[μ g.Ω] f)
    (ht : Tendsto Z atTop (𝓝 x)) : Strong g U f := by
  refine ⟨hU,hf,?_⟩
  have he (i) : sqMass g.Ω (U i - f) = ‖Z i - x‖^2 :=
    (sq_eq ((Lp.coeFn_sub ..).trans ((hZ i).sub hx))).symm
  simpa only [he,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
    ((ht.sub_const x).norm.pow 2)

lemma Strong.project (k : Strong g U f) (b : Setup g h R) (hr : TubeLap.Profile g h r) :
    Converges g.ell (fun i => g.projected h r (U i)) (g.projected h r f) := by
  refine ⟨fun i => scalar b hr (k.terms i),scalar b hr k.limit,?_⟩
  obtain ⟨C,hC⟩ := amount_sq (b:=b) hr
  apply Wall.norm_from_sq (fun _ => amount_nonneg _ _)
  have he := k.small.const_mul C
  rw [mul_zero] at he
  refine squeeze_zero (fun _ => sq_nonneg _) (fun i => ?_) he
  rw [← project_sub b hr (k.terms i) k.limit]
  exact hC _ ((k.terms i).sub k.limit).mem

end Tangential.MomentSize
