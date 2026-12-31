module
public import Proofs.PhaseWindow.Coords

/-! Pullback of speed estimates to the Cartesian phase disk without division by the radius. -/
@[expose] public noncomputable section
namespace Tangential.PhaseWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

lemma speed_smooth : ContDiff ℝ ∞ toSpeed := by
  unfold toSpeed PhaseScalar.level action dot2
  fun_prop

lemma label_smooth : ContDiff ℝ ∞ label := speed_smooth.comp param.contDiff

lemma label_coeff (hg : g.Admissible) (I : ℝ) (v : WPoint) (L : KPoint →L[ℝ] ℝ) :
    Bounded (window I) 0 (fun _ x => L (fderiv ℝ label x v)) := by
  let r := fun p => L (fderiv ℝ toSpeed p (param v))
  have hr : ContDiff ℝ ∞ r :=
    L.contDiff.comp ((speed_smooth.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const)
  have hp (p : Point) : r (translated g p) = r p := by
    have he : (fun q : Point => toSpeed (q+(0,g.ell,0))) =
        fun q => toSpeed q + kShift g := by
      funext q
      simp [toSpeed,PhaseScalar.level,kShift]
    have ht : translated g p = p + (0,g.ell,0) := by ext <;> simp [translated]
    unfold r
    rw [ht,← fderiv_comp_add_right,he,fderiv_add_const]
  refine (periodic hg (I:=I) (k:=r) (fun _ _ => hr.contDiffAt) hp).congr ?_
  refine Eventually.of_forall fun _ _ _ => Eventually.of_forall fun x => ?_
  change r (param x) = L (fderiv ℝ label x v)
  rw [label,fderiv_comp x (speed_smooth.differentiable (by simp) _) (param.differentiable _),
    param.fderiv]
  rfl

lemma tier_sum {ι : Type*} {f : ι → ℝ → Profile} {s : Finset ι}
    (h : ∀ i ∈ s, Tier (window I) (Rate (window I) n 0) m (f i)) :
    Tier (window I) (Rate (window I) n 0) m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Tier.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def pull (K : ℝ → Speed) : ℝ → Profile := fun t => K t ∘ label

lemma pull_bounded (hg : g.Admissible) (hk : Bounded (actions I) n K) :
    Bounded (window I) n (pull K) := by
  intro m
  induction m generalizing K with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hk.base
    refine ⟨?_,C,hC,?_⟩
    · filter_upwards [hk.reg] with t ht x hx
      exact (ht _ (label_mem hx)).comp x label_smooth.contDiffAt
    filter_upwards [hb] with t ht x hx
    simpa only [weight,zero_mul,pull,Function.comp_apply] using ht _ (label_mem hx)
  | succ m ih =>
    refine ⟨ih hk,fun v => ?_⟩
    let b := Module.finBasis ℝ KPoint
    let r := fun i (_ : ℝ) x =>
      LinearMap.toContinuousLinearMap (b.coord i) (fderiv ℝ label x v)
    have hb (i) : Bounded (window I) 0 (r i) := label_coeff hg _ _ _
    have hh (i) : Tier (window I) (Rate (window I) n 0) m
        (pull (PhaseBound.diff (b i) K) * r i) := by
      apply (ih (hk.next (b i))).product (hb i m)
      intro _ _ ha hc
      simpa only [add_zero] using ha.mul hc
    refine (tier_sum (s:=Finset.univ) (fun i _ => hh i)).congr ?_
    filter_upwards [hk.reg.differentiable] with t ht x hx
    filter_upwards [label_smooth.continuous.continuousAt.eventually (ht _ (label_mem hx))]
      with y hy
    simp only [Finset.sum_apply,Pi.mul_apply,pull,PhaseBound.diff,Function.comp_apply,
      fderiv_comp y hy (label_smooth.differentiable (by simp) _),ContinuousLinearMap.comp_apply]
    conv_rhs => rw [← b.sum_repr (fderiv ℝ label y v),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl

end Tangential.PhaseWindow
