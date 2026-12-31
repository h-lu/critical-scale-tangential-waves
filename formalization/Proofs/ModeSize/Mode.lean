module
public import Proofs.ModeSize.Mass

/-! Smooth homogeneous representatives and their L² normalizations. -/
@[expose] public noncomputable section
namespace Tangential.ModeSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeDecay ModePeak TubeMeasure ForcedPeak

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H J : Steps} {U F : Solutions}


open scoped RealInnerProductSpace
variable {S : Wall.System g h u} {z : graph g.Ω}

lemma up_to_wall (he : S.Eigen z a) (hf : ContinuousOn f g.closed)
    (hr : ⇑(Wall.J g.Ω z) =ᵐ[μ g.Ω] f) : ContDiffOn ℝ ∞ f g.closed := by
  have hw := (poisson_iff (represents z) EventuallyEq.rfl).mp (S.poisson.mp he)
  have hl : Wall.Polynomial g.Ω (rep z) (S.forcing a z) 0 (Wall.System.density g h u a) 0 := by
    refine ⟨contDiffOn_const,S.smooth_density a,contDiffOn_const,?_⟩
    simpa only [rep,Wall.poly,zero_mul,add_zero,zero_add] using
      (S.forcing_eq (x:=z) (a:=a) EventuallyEq.rfl)
  exact (S.dom.smooth_neumann (represents z).form (Lp.memLp _) hw hl hf hr).1

lemma homogeneous (he : S.Eigen z a) (hv : Rep z (jet f)) (hf : g.Mode h u a f) :
    Homogeneous g h (TubeWeak.pot g h u a) f := by
  refine ⟨up_to_wall he hf.1.1.continuousOn hv.val,hf.2.1,fun x hx => ?_⟩
  have hm := hf.2.2.2.2 _ hx
  rw [Geometry.P] at hm
  rw [TubeLap.op,TubeWeak.pot]
  linarith only [hm]

lemma nonzero_of_pos (hs : 0 < sqMass g.Ω f) : ∃ x ∈ g.Ω, f x ≠ 0 := by
  by_contra! he
  exact hs.ne' (setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [he x hx]; norm_num)

lemma normalized {r : S.Resolution} {i : ℕ} (he : Rep (r.vec i) (jet f)) :
    l2Norm g.Ω f = 1 := by
  change √(sqMass g.Ω (jet f).1) = 1
  rw [← he.mass,r.mass,r.basis.orthonormal.1]
  norm_num

end Tangential.ModeSize
