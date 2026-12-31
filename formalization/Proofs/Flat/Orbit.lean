module
public import Proofs.Flat.Generator

/-! The translated Riesz load gains one tangential derivative even
for a merely square-integrable right hand side. -/
@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
variable {u v : M}

lemma shift_graph (a : V) (s : ℝ) :
    ∃ b : V, j b = T s (j a) ∧ x b = T s (x a) ∧ y b = T s (y a) := by
  let b : Triple D := WithLp.toLp 2 (T s (j a),WithLp.toLp 2 (T s (x a),T s (y a)))
  refine ⟨⟨b,?_⟩,rfl,rfl,rfl⟩
  simp only [graph,Submodule.mem_iInf,Submodule.mem_inf]
  intro φ
  let ψ : Test D := ⟨_,shifted_test φ.property (-s)⟩
  have hl : T (-s) ((testL φ).toLp _) = (testL ψ).toLp _ :=
    Lp.ext ((T_rep (testL φ).coeFn_toLp _).trans (testL ψ).coeFn_toLp.symm)
  have hx : T (-s) ((testX φ).toLp _) = (testX ψ).toLp _ := by
    apply Lp.ext
    exact (T_rep (testX φ).coeFn_toLp _).trans ((EventuallyEq.of_eq (dx_slide ..).symm).trans
      (testX ψ).coeFn_toLp.symm)
  have hy : T (-s) ((testY φ).toLp _) = (testY ψ).toLp _ :=
    Lp.ext ((T_rep (testY φ).coeFn_toLp _).trans (testY ψ).coeFn_toLp.symm)
  have he (u v : M) : ⟪u,T s v⟫ = ⟪T (-s) u,v⟫ := by rw [adj,neg_neg]
  change (⟪(testL φ).toLp _,T s (x a)⟫ + ⟪(testX φ).toLp _,T s (j a)⟫ = 0 ∧
    ⟪(testL φ).toLp _,T s (y a)⟫ + ⟪(testY φ).toLp _,T s (j a)⟫ = 0)
  simp only [he,hl,hx,hy]
  have ha := a.property
  simp only [graph,Submodule.mem_iInf,Submodule.mem_inf] at ha
  exact ha ψ

def liftT (s : ℝ) (a : V) := (shift_graph a s).choose
lemma j_shift (s : ℝ) (a : V) : j (liftT s a) = T s (j a) := (shift_graph a s).choose_spec.1
lemma x_shift (s : ℝ) (a : V) : x (liftT s a) = T s (x a) := (shift_graph a s).choose_spec.2.1
lemma y_shift (s : ℝ) (a : V) : y (liftT s a) = T s (y a) := (shift_graph a s).choose_spec.2.2
lemma zero_shift (a : V) : liftT 0 a = a :=
  J_injective opened ((j_shift ..).trans (T_zero _))

lemma dual_exists (A : V →L[ℝ] M) : ∃ B : M →L[ℝ] V, ∀ f v, ⟪B f,v⟫ = ⟪f,A v⟫ :=
  adj_exists (E:=V) (F:=M) A

def dual (A : V →L[ℝ] M) : M →L[ℝ] V := (dual_exists A).choose
lemma dual_apply (A : V →L[ℝ] M) (u : M) (v : V) : ⟪dual A u,v⟫ = ⟪u,A v⟫ :=
  (dual_exists A).choose_spec u v

lemma primitive (u : M) (t : ℝ) :
    dual j (T t u) - dual j u = -dual x (∫ s in (0:ℝ)..t, T s u) := by
  apply ext_inner_right ℝ
  intro v
  have he (s : ℝ) : HasDerivAt (fun r => ⟪T r u,j v⟫) (-⟪T s u,x v⟫) s := by
    simp_rw [adj]
    have hh := ((der_val v (-s)).scomp s (hasDerivAt_neg s))
    simpa only [Function.comp_def,neg_one_smul,map_neg] using!
      (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt s hh
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
    (((T_cont u).inner (𝕜:=ℝ) continuous_const).neg.intervalIntegrable (0:ℝ) t)
  rw [T_zero,intervalIntegral.integral_neg] at hh
  rw [inner_sub_left,inner_neg_left,dual_apply,dual_apply,dual_apply,← hh]
  have hi := (innerSL ℝ (x v)).intervalIntegral_comp_comm ((T_cont u).intervalIntegrable
    (μ:=volume) (0:ℝ) t)
  change (∫ s in (0:ℝ)..t, ⟪x v,T s u⟫) = ⟪x v,∫ s in (0:ℝ)..t,T s u⟫ at hi
  simp only [real_inner_comm _ (x v)] at hi
  rw [hi]

lemma load_deriv (u : M) (t : ℝ) : HasDerivAt (fun s => dual j (T s u))
    (-dual x (T t u)) t := by
  rw [show (fun s => dual j (T s u)) =
      fun s => -dual x (∫ r in (0:ℝ)..s, T r u) + dual j u from
    funext fun s => sub_eq_iff_eq_add.mp (primitive u s)]
  exact ((dual x).hasFDerivAt.comp_hasDerivAt t
    (intervalIntegral.integral_hasDerivAt_right ((T_cont u).intervalIntegrable _ _)
      ((T_cont u).stronglyMeasurableAtFilter _ _) (T_cont u).continuousAt)).neg.add_const _

end Tangential.Wall.Flat
