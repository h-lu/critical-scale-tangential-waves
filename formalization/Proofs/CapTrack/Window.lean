module
public import Proofs.CapTrack.Compare

/-! Comparison in physical position over a translated time window, with the reference orbit fixed at the center. -/
@[expose] public noncomputable section
namespace Tangential.CapTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk PhaseGraph CylPath CapOrbit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ}

open CapDrift

def disk (Z : ℝ → Pt) (I₀ : ℝ) := ∀ t, action (Z t) ≤ I₀

lemma path (hv : d.Valid h) (hz : action Z ≤ I₀) :
    Path d h 1 (action Z) := ⟨hv,right_mem_Icc.mpr zero_le_one,act _,hz⟩

lemma tracking (d : Built g c A I₀) (h : ℝ) (hz : Differentiable ℝ z₀)
    (ht : disk z₀ I₀) (he : ∀ t, mag (deviation d h z₀ t) ≤ e)
    (hL : 0 < L) (hl : RateBound d h L) (hK : 0 < K) (hk : ProfileBound d h K)
    (w : Path d h 1 I) (ha : action (z₀ y) = I) (hi : zed d h I δ y = z₀ y)
    (hs : ∀ t s, |(gap d h f t (z₀ t)).1 s| ≤ η)
    (hx : |x.1-y| ≤ T) :
    |CapInterp.diff d h f I δ x| ≤ η + K * (loss I₀ L T * e) := by
  have h₁ := compare w hz ht he hL hl ha hi hx
  have h₂ := hk (h*x.1) x.2 (z₀ x.1) (zed d h I δ x.1) (ht _)
    ((zed_act w.act.1 _ _ _ _).trans_le w.act.2)
  rw [CapInterp.diff,Pi.sub_apply,free_eq]
  exact (abs_sub_le _ (d.W h (1,h*x.1,x.2,z₀ x.1)) _).trans
    (add_le_add (hs x.1 x.2) (h₂.trans (mul_le_mul_of_nonneg_left h₁ hK.le)))

lemma across (d : Built g c A I₀) (hK : 0 < K) (hL : 0 < L) (hT : 0 ≤ T) :
    ∃ e > 0, ∀ h, d.Valid h → RateBound d h L → ProfileBound d h K →
      ∀ z₀ : ℝ → Pt, Differentiable ℝ z₀ → disk z₀ I₀ →
      ∀ η ≥ 0, (∀ t, mag (deviation d h z₀ t) ≤ e*η) →
      ∀ f, (∀ t s, |(gap d h f t (z₀ t)).1 s| ≤ η) →
      ∀ y, ∀ x : Pt, |x.1-y| ≤ T →
        |CapInterp.diff d h f (action (z₀ y)) (offset d h (z₀ y) y) x| ≤ 2*η := by
  have hv := loss_nonneg hL.le hT I₀
  let M := K*loss I₀ L T
  have hm : 0 ≤ M := mul_nonneg hK.le hv
  refine ⟨1/(M+1),by positivity,fun h hh hl hk z₀ hz ht η hη he f hs y x hx => ?_⟩
  apply (tracking d h hz ht he hL hl hK hk (path hh (ht y)) rfl (start _ _ _ _) hs hx).trans
  rw [two_mul,← mul_assoc,← mul_assoc]
  apply add_le_add le_rfl
  exact mul_le_of_le_one_left hη (show M*(1/(M+1)) ≤ 1 by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith)

end Tangential.CapTrack
