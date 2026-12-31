module
public import Proofs.Levels.Spectrum

@[expose] public noncomputable section
namespace Tangential.Wall.Iteration
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {a : ℝ}

def shifted (S : Set Pt) (a : ℝ) : graph S →L[ℝ] graph S :=
  ContinuousLinearMap.id ℝ _ + (a-1) • (inverse S).comp (J S)

lemma shifted_pair (a : ℝ) (u v : graph S) :
    ⟪shifted S a u,v⟫ = ⟪u,v⟫ + (a-1)*⟪J S u,J S v⟫ := by
  have he : ⟪(a-1) • inverse S (J S u),v⟫ = (a-1)*⟪inverse S (J S u),v⟫ :=
    real_inner_smul_left (inverse S (J S u)) v (a-1)
  change ⟪u + (a-1) • inverse S (J S u),v⟫ = _
  rw [inner_add_left,he,inverse_pair]

lemma bijective (S : Set Pt) (ha : 1 ≤ a) : Function.Bijective (shifted S a) := by
  apply Flat.graph_bijective _ one_pos
  intro u
  rw [one_mul,shifted_pair,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg _))

def lift (S : Set Pt) (ha : 1 ≤ a) : H S →L[ℝ] graph S :=
  (ContinuousLinearEquiv.ofBijective (shifted S a)
    (LinearMap.ker_eq_bot.mpr (bijective S ha).1)
    (LinearMap.range_eq_top.mpr (bijective S ha).2)).symm.toContinuousLinearMap.comp (inverse S)

variable (ha : 1 ≤ a) (f : H S)

lemma shifted_lift : shifted S a (lift S ha f) = inverse S f :=
  (ContinuousLinearEquiv.ofBijective (shifted S a)
    (LinearMap.ker_eq_bot.mpr (bijective S ha).1)
    (LinearMap.range_eq_top.mpr (bijective S ha).2)).apply_symm_apply _

lemma lift_poisson : Poisson (lift S ha f) (f-a • J S (lift S ha f)) := by
  intro v
  have ht := shifted_pair a (lift S ha f) v
  rw [shifted_lift,inverse_pair,graph_inner] at ht
  rw [inner_sub_left,real_inner_smul_left]
  linarith only [ht]

variable (d : Domain S)

def input (S : Set Pt) (ha : 1 ≤ a) : H S →L[ℝ] H S :=
  ContinuousLinearMap.id ℝ _ - a • (J S).comp (lift S ha) + (J S).comp (lift S ha)

lemma inverse_input : inverse S (input S ha f) = lift S ha f :=
  inverse_unique (lift_poisson ha f)

def solve : Space S →L[ℝ] Space S :=
  (d.reader.comp (input S ha)).comp ⟨d.includeMass,d.include_cont⟩

lemma include_solve (r : Space S) :
    d.includeMass (solve ha d r) = J S (lift S ha (d.includeMass r)) := by
  change d.includeMass (d.readL (input S ha (d.includeMass r))) = _
  rw [d.readL_eq,inverse_input]

lemma solve_ae (r : Space S) :
    ⇑(J S (lift S ha (d.includeMass r))) =ᵐ[μ S] extend (solve ha d r) := by
  rw [← include_solve]
  exact d.ae_include _

end Tangential.Wall.Iteration
