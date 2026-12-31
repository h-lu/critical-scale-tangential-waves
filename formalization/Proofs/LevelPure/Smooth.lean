module
public import Proofs.LevelPure.Equation

/-! Smoothness in the symmetric problem with arbitrary smooth physical forcing. -/
@[expose] public noncomputable section
namespace Tangential.LevelPure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit
open TubeMoment ReflectLift
open scoped RealInnerProductSpace

variable {g : Geometry} {h a k d : ℝ} {R u f V r : Field} {v : Jet}
  {x y : graph g.Ω} {q : Line}
variable (b : Setup g h R)

namespace Forced
variable (e : Forced g h V R d f v)
include e

lemma order (n : ℕ) : ContDiff ℝ n (moment g h v.1 R) := by
  let t := e.relation
  let b := e.setup
  have hr := TubeLap.base b
  have hm : g.projected h R v.1 =ᵐ[volume] moment g h v.1 R := t.continuous.1
  induction n with
  | zero => rw [Nat.cast_zero,contDiff_zero]; exact t.continuous.2
  | succ n ih =>
    have he (r : Field) : g.projected h r v.1 =ᵐ[volume] moment g h v.1 R * g.sectionPair h R r :=
      (all_moments b e.pure r).trans (hm.mul EventuallyEq.rfl)
    have hc (r : Field) (hs : TubeLap.Profile g h r) :
        ContDiff ℝ n (moment g h v.1 R * g.sectionPair h R r) :=
      ih.mul ((coeff b hs).of_le (by simp))
    have hq := TubeSource.projected_smooth b (profile b) e.smooth
    exact t.improve (he _) (hc _ (hr.velocity b)) ((he _).sub (EventuallyEq.rfl
      (f:=d • g.projected h (weight g h R) f)))
      ((hc _ (hr.action b e.potential)).sub ((hq.of_le (by simp)).const_smul d))

lemma regular : ∃ q, Scalar g.ell q ∧ g.projected h R v.1 =ᵐ[volume] q := by
  have hl := e.relation.continuous
  exact ⟨moment g h v.1 R,⟨contDiff_infty.mpr e.order,periodic_rep (e.setup.periodic _) hl.1 hl.2⟩,hl.1⟩

lemma realize (hx : Rep x v) : ∃ q, Scalar g.ell q ∧ Rep x (jet (lift g h R q)) := by
  obtain ⟨q,hq,he⟩ := e.regular
  exact ⟨q,hq,reconstruct e.setup hx ((iff_mem e.setup hx).mpr e.pure) hq he⟩

end Forced

variable (S : Wall.System g h u)

def Stationary (b : Setup g h R) (S : Wall.System g h u) (k d : ℝ) (x y : graph g.Ω) :=
  x ∈ space b ∧ ∀ z ∈ space b, S.B x z - (-k + S.offset)*⟪J g.Ω x,J g.Ω z⟫ =
    d * ⟪J g.Ω y,J g.Ω z⟫

theorem stationary (hv : Stationary b S k d x y) (hy : Rep y (jet f))
    (hf : ContDiffOn ℝ ∞ f g.Ω) : ∃ q, Scalar g.ell q ∧ Rep x (jet (lift g h R q)) := by
  have hx := represents x
  have ht : Forced g h (TubeWeak.pot g h u (-k)) R d f (rep x) := by
    refine ⟨b,(S.smooth.mono subset_closure).sub contDiffOn_const,(iff_mem b hx).mp hv.1,
      hy.form.2.1,hf,fun q hq => ?_⟩
    have hp := pure b hq
    obtain ⟨z,hz⟩ := encode (f:=jet (lift g h R q)) hp.1
    have hh := hv.2 z ((iff_mem b hz).mpr hp)
    rw [TubeWeak.green S hx hz ((hq.test (TubeLap.base b)).physical b),inner_eq hy.val hz.val] at hh
    exact hh
  exact ht.realize hx

end Tangential.LevelPure
