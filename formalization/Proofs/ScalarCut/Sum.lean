module
public import Proofs.ScalarCut.Disjoint

/-! Bilinear residuals and scalar traces of finite sums of nodal restrictions. -/
@[expose] public noncomputable section
namespace Tangential.ScalarCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ScalarRow ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment ReflectLift
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {l r T : ℝ} {z : Pt} {D : Set Pt}


lemma isotropic {E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
    {J : E →L[ℝ] F} {X : Fin n → E}
    (he : ∀ i j, B (X i) (X j) - a * ⟪J (X i),J (X j)⟫ = 0) (w : Fin n → ℝ) :
    B (∑ i, w i • X i) (∑ i, w i • X i) - a * ⟪J (∑ i, w i • X i),J (∑ i, w i • X i)⟫ = 0 := by
  have ho (i j) := sub_eq_zero.mp (he i j)
  apply sub_eq_zero.mpr
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum,ho]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma zero_sum {X : Fin n → space b} (S : Wall.System g h u)
    (he : ∀ i j, gap b S a (X i) (X j) = 0) (w : Fin n → ℝ) :
    gap b S a (RayMin.part X w) (RayMin.part X w) = 0 :=
  isotropic (E:=space b) (F:=Target g) (B:=PairSpace.energy b S 0) (J:=injection b 0)
    (a:=a+S.offset) (X:=X) he w

lemma map_sum_ae {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (L : E →L[ℝ] LevelAxis.Scalar g) {X : Fin n → E} {P : Fin n → Line}
    (hp : ∀ i, ⇑(L (X i)) =ᵐ[LevelAxis.Y g] P i) (w : Fin n → ℝ) :
    ⇑(L (∑ i, w i • X i)) =ᵐ[LevelAxis.Y g] ∑ i, w i • P i := by
  suffices hA : ∀ s : Finset (Fin n),
      ⇑(L (∑ i ∈ s, w i • X i)) =ᵐ[LevelAxis.Y g] ∑ i ∈ s, w i • P i
    from hA Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,map_zero]
    exact Lp.coeFn_zero ..
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,map_add,map_smul]
    exact (Lp.coeFn_add ..).trans (((Lp.coeFn_smul (w i) _).trans
      ((hp i).const_smul (w i))).add ih)

lemma trace_sum {X : Fin n → space b} {P : Fin n → Arc g.ell q}
    (hq : Scalar g.ell q) (hp : ∀ i, Trial b (P i) (X i)) (w : Fin n → ℝ) :
    ⇑(trace b (RayMin.part X w)) =ᵐ[LevelAxis.Y g] ∑ i, w i • (P i).segment.indicator q :=
  map_sum_ae (X:=X) (trace b) (fun i => (hp i).read hq) w

end Tangential.ScalarCut
