module
public import Proofs.ThreeModes.Cost

/-! A cluster of three levels would give a nonzero approximate mode with vanishing data. -/
@[expose] public noncomputable section
namespace Tangential.ThreeModes
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeSize ForcedPeak Reflection MomentSize
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H : Steps} {U F : Solutions}

variable {S : Wall.System g h u} {r : S.Resolution}
  {i : Fin 3 → ℕ} {w : Fin 3 → Field} {z : Fin 3 → ℝ} {ξ : Line} {y : ℝ}

variable {l : Fin 3 → ℝ}
open ModePeak ModeDecay


structure Ready (g : Geometry) (h d C a L δ D : ℝ) : Prop where
  step : h ∈ Ioc (0:ℝ) 1
  small : Cheap (weight g D) δ h
  outer : ∀ {V f}, Homogeneous g h V f → Walls g h V d C →
    Outer g h f (margin g a L+δ)
  bound : ∀ {V f}, Homogeneous g h V f → Walls g h V d C → (∃ x ∈ g.Ω, f x ≠ 0) →
    h*g.supNorm f ≤ D*l2Norm g.Ω f

lemma ready (hg : g.Admissible) (hd : 0 < d) (hC : 0 < C) (ha : 0 < a) (hL : 0 < L)
    (hδ : 0 < δ) : ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Ready g h d C a L δ D := by
  obtain ⟨D,hD,he⟩ := ModeSize.uniform hg hd hC
  have hM : 0 < margin g a L+δ := by
    have := hg.length
    have := hg.tubular.1
    unfold margin; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [Wall.Jet.small_one,cheap (show 0 < weight g D by unfold weight; positivity) hδ,
    ModeSize.outer hg hd C hM,he] with h hh hp ho hb
  exact ⟨hh,hp,ho,hb⟩

namespace Packet
variable (e : Packet g h u l w) (hg : g.Admissible) (b : Ready g h d C a L δ D)
  (hw : ∀ j, Walls g h (TubeWeak.pot g h u (l j)) d C)
include e b hw

lemma sizes (j : Fin 3) : h*g.supNorm (w j) ≤ D := by
  simpa only [e.unit,mul_one] using
    b.bound (e.smooth j) (hw j) (nonzero_of_pos (e.modes j).2.2.2.1)

include hg

lemma exterior (hz : z ≠ 0) : Outer g h (lin w z) (margin g a L) := by
  intro N hN he x hx hd
  have hl (j : Fin 3) : |w j x| ≤ g.supNorm (w j)*exp (-δ/h)*exp (-margin g a L/h) := by
    have hp := sup_pos hg (e.regular j) (nonzero_of_pos (e.modes j).2.2.2.1)
    have h₁ := b.outer (e.smooth j) (hw j) _ hp (ForcedPeak.upper hg (e.regular j)) x hx hd
    rw [mul_assoc,← exp_add,show -δ/h + -margin g a L/h = -(margin g a L+δ)/h by ring]
    exact h₁
  rw [lin_apply]
  apply (e.control hg b.step.1 (e.sizes b hw) b.small z hz (exp_pos _).le hl).trans
  obtain ⟨p,hp,ht,_⟩ := attained hg (reg e.regular z)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (ht.symm.trans_le (he p hp)) b.step.1.le).trans (mul_le_of_le_one_right hN.le b.step.2)) (exp_pos _).le

lemma trial (hz : z ≠ 0)
    (hl : ∀ j, |l j-l 0| ≤ exp (-(K+2*a*g.r₀+δ)/h)) :
    Trial g h (TubeWeak.pot g h u (l 0)) (lin w z) d C a L K h := by
  refine ⟨reg e.regular z,e.nonzero z hz,hw 0,e.exterior hg b hw hz,fun x hx => ?_⟩
  rw [op_sum hg e.regular _ _ hx]
  apply e.control hg b.step.1 (e.sizes b hw) b.small z hz (exp_pos _).le
  intro j
  have he := (e.modes j).2.2.2.2 x hx
  rw [Geometry.P] at he
  rw [show TubeLap.op h (TubeWeak.pot g h u (l 0)) (w j) x = w j x * (l j-l 0) by
    rw [TubeLap.op,TubeWeak.pot]; linarith only [he],
    abs_mul,mul_assoc,← exp_add,
    show -δ/h + -(K+2*a*g.r₀)/h = -(K+2*a*g.r₀+δ)/h by ring]
  exact mul_le_mul (ForcedPeak.upper hg (e.regular j) x (subset_closure hx)) (hl j)
    (abs_nonneg _) (sup_pos hg (e.regular j) (nonzero_of_pos (e.modes j).2.2.2.1)).le

end Packet

end Tangential.ThreeModes
