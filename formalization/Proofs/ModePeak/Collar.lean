module
public import Proofs.ModePeak.Weighted

/-! The weighted maximum remains in the inner collar, even with a tangential cost of order one over h. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

variable {T : Line} {m t : ℝ}

def Outer (g : Geometry) (h : ℝ) (f : Field) (B : ℝ) :=
  ∀ N > 0, (∀ x ∈ g.closed, |f x| ≤ N) →
    ∀ x ∈ g.closed, g.r₀/4 ≤ g.distCurve x → |f x| ≤ N*exp (-B/h)

lemma supremum (hg : g.Admissible) (hh : 0 < h) (hK : 0 < K) (ho : Outer g h f K)
    (hf : ContDiffOn ℝ ∞ f g.closed) (hn : ∃ x ∈ g.Ω, f x ≠ 0) :
    ∃ q : Pt, q.2 ∈ core g h ∧ 0 < |g.tubeField h f q| ∧
      ∀ x ∈ g.closed, |f x| ≤ |g.tubeField h f q| := by
  obtain ⟨x,hx,hn⟩ := hn
  obtain ⟨v,hv,hm⟩ := hg.compact.exists_isMaxOn ⟨x,subset_closure hx⟩ hf.continuousOn.abs
  have hp : 0 < |f v| := (abs_pos.mpr hn).trans_le (hm (subset_closure hx))
  have hd : g.distCurve v < g.r₀/4 := by
    by_contra! h
    exact (ho _ hp (fun _ hz => hm hz) v hv h).not_gt (mul_lt_of_lt_one_right hp
      (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hK) hh)))
  have hr := hg.tubular.1
  have he : v ∈ zone g := show g.distCurve v < g.r₀ by linarith
  rw [← (Tube.mk hg hh).image] at he
  obtain ⟨q,hq,rfl⟩ := he
  rw [distance hg (panel_subset hq)] at hd
  exact ⟨q,show |h*q.2| ≤ g.r₀/2 by linarith,hp,fun _ hz => hm hz⟩

lemma Top.collar (e : Top g h f a T m p) (hg : g.Admissible) (hh : 0 < h)
    (ha : 0 < a) (hL : 0 < L) (u : Scale T L)
    (ho : Outer g h f (L*g.ell+a*g.r₀+1))
    (hf : ContDiffOn ℝ ∞ f g.closed) (hn : ∃ x ∈ g.Ω, f x ≠ 0) :
    0 < |g.tubeField h f p| ∧ |h*p.2| < g.r₀/4 := by
  have hr := hg.tubular.1
  have ht := hg.length
  obtain ⟨q,hq,h₀,hb⟩ := supremum hg hh (by positivity) ho hf hn
  obtain ⟨y,hy,he,_⟩ := u.reduce hg m q.1
  have hv : g.tubeField h f (y,q.2) = g.tubeField h f q :=
    congrArg f (orbit hg he).symm
  have hl : |g.tubeField h f q| * exp (-(L*g.ell)/h) ≤ score g h f a T m p := by
    apply le_trans _ (e.max (y,q.2) hq)
    rw [score,hv]
    apply mul_le_mul_of_nonneg_left _ h₀.le
    apply exp_le_exp.mpr
    rw [neg_div]
    change -(L*g.ell/h) ≤ a*|q.2|-cost T m y/h
    linarith only [div_le_div_of_nonneg_right (u.bound hL hy) hh.le,mul_nonneg ha.le (abs_nonneg q.2)]
  have hpos := (mul_pos h₀ (exp_pos _)).trans_le hl
  refine ⟨pos_of_mul_pos_left hpos (exp_pos _).le,?_⟩
  by_contra! hfar
  have hc : p ∈ cover g h := core_mem hg e.inner p.1
  have hd := ho _ h₀ hb (chart g h p) (subset_closure (zone_subset hg (maps hg hc)))
    ((distance hg hc).symm ▸ hfar)
  apply hl.not_gt
  unfold score
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
  rw [mul_assoc,← exp_add]
  apply mul_lt_mul_of_pos_left _ h₀
  apply exp_lt_exp.mpr
  have hx : h*|p.2| ≤ g.r₀/2 := by
    simpa only [abs_mul,abs_of_pos hh] using (show |h*p.2| ≤ g.r₀/2 from e.inner)
  have hcost : 0 ≤ cost T m p.1 := abs_nonneg _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hx ha.le,hcost,mul_pos ha hr]

end Tangential.ModePeak
