module
public import Proofs.ModePeak.Cost

/-! Selecting an actual weighted maximum on the arclength cover by reducing to two periods. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

variable {T : Line} {m t : ℝ}

def score (g : Geometry) (h : ℝ) (f : Field) (a : ℝ) (T : Line) (m : ℝ) (p : Pt) :=
  |g.tubeField h f p| * exp (a*|p.2| - cost T m p.1/h)

structure Top (g : Geometry) (h : ℝ) (f : Field) (a : ℝ) (T : Line) (m : ℝ) (p : Pt) : Prop where
  base : p.1 ∈ arc g m
  inner : p.2 ∈ core g h
  max : ∀ z : Pt, z.2 ∈ core g h → score g h f a T m z ≤ score g h f a T m p

lemma top (hg : g.Admissible) (hh : 0 < h) (hf : ContDiffOn ℝ ∞ f g.closed)
    (a : ℝ) (u : Scale T L) (m : ℝ) : ∃ p, Top g h f a T m p := by
  have hs : IsCompact (arc g m ×ˢ core g h) := isCompact_Icc.prod (compact_core g hh)
  have hn : (m,0) ∈ arc g m ×ˢ core g h :=
    ⟨⟨sub_le_self _ hg.length.le,le_add_of_nonneg_right hg.length.le⟩,
      show |h*0| ≤ g.r₀/2 by rw [mul_zero,abs_zero]; exact (half_pos hg.tubular.1).le⟩
  have ht : ContinuousOn (g.tubeField h f) (arc g m ×ˢ core g h) :=
    hf.continuousOn.comp (chart_smooth hg h).continuous.continuousOn
      (fun p hp => subset_closure (zone_subset hg (maps hg (core_mem hg hp.2 p.1))))
  have hc : ContinuousOn (score g h f a T m) (arc g m ×ˢ core g h) :=
    ht.abs.mul ((Real.continuous_exp.comp ((continuous_const.mul continuous_snd.abs).sub
      (((u.cont.comp continuous_fst).sub continuous_const).abs.div_const h))).continuousOn)
  obtain ⟨p,hp,hm⟩ := hs.exists_isMaxOn ⟨_,hn⟩ hc
  refine ⟨p,hp.1,hp.2,fun z hz => ?_⟩
  obtain ⟨y,hy,he,hb⟩ := u.reduce hg m z.1
  apply le_trans _ (hm (show (y,z.2) ∈ arc g m ×ˢ core g h from ⟨hy,hz⟩))
  have hor : g.tubeField h f z = g.tubeField h f (y,z.2) := congrArg f (orbit hg he)
  rw [score,score,hor]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_sub le_rfl (div_le_div_of_nonneg_right hb hh.le))) (abs_nonneg _)

lemma Top.transfer (e : Top g h f a T m p) (hz : z.2 ∈ core g h) :
    |g.tubeField h f z| ≤ |g.tubeField h f p| *
      exp ((cost T m z.1 - cost T m p.1)/h + a*(|p.2|-|z.2|)) := by
  rw [show (cost T m z.1 - cost T m p.1)/h + a*(|p.2|-|z.2|) =
    (a*|p.2|-cost T m p.1/h) - (a*|z.2|-cost T m z.1/h) by ring,
    exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  exact e.max z hz

lemma Top.local_bound (e : Top g h f a T m p) (hz : z.2 ∈ core g h)
    (hh : 0 < h) (u : Scale T L) (hL : 0 < L) (ht : |z.1-p.1| ≤ h*t) :
    |g.tubeField h f z| ≤ |g.tubeField h f p| * exp (L*t + a*(|p.2|-|z.2|)) := by
  apply (e.transfer hz).trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply exp_le_exp.mpr
  apply add_le_add_left
  rw [div_le_iff₀ hh]
  exact (u.change m _ _).trans ((mul_le_mul_of_nonneg_left ht hL.le).trans_eq (by ring))

end Tangential.ModePeak
