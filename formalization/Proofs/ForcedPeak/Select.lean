module
public import Proofs.ForcedPeak.Height

/-! Uniform confinement for the weighted peak of an approximate solution. -/
@[expose] public noncomputable section
namespace Tangential.ForcedPeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModePeak ModeDecay TubeMeasure ModeBounds Wall

variable {g : Geometry} {h c C a L K M D S t ε m y : ℝ}
  {f V : Field} {p q : Pt} {T : Line}

variable {b : ModePeak.Bounds L}


structure Marked (g : Geometry) (h : ℝ) (V f : Field) {L : ℝ} (b : Bounds L)
    (T : Line) (m K ε : ℝ) (p : Pt) : Prop where
  trial : Trial g h V f b.c b.C b.a L K ε
  step : Step g h
  scale : Scale T L
  reach : Reach g T m K
  peak : Peak g h f b.a T m p
  bound : |p.2| ≤ b.B
  small : ε ∈ Icc 0 b.K

lemma select (hg : g.Admissible) (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hL : 0 < L) :
    ∃ b : Bounds L, b.c = c ∧ b.C = C ∧ b.a = a ∧ b.K = 1 ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {V f K ε T m}, Trial g h V f c C a L K ε →
      ε ∈ Icc 0 1 → Scale T L → Reach g T m K → ∃ p, Marked g h V f b T m K ε p := by
  obtain ⟨d,N,hd,hN,hb⟩ := coefficients hg
  refine ⟨⟨c,C,a,1,radius c C d N (exp (L+a)) 1,hc,hC,ha,one_pos,
    by unfold radius; positivity,hL⟩,rfl,rfl,rfl,rfl,?_⟩
  filter_upwards [step hg,Wall.Jet.small_one] with h s hh V f K ε T m v hε u hr
  obtain ⟨p,t⟩ := top hg s.pos v.smooth a u m
  have hx := t.collar hg s.pos ha hL u v.outer v.smooth v.nonzero
  have e : Peak g h f a T m p := ⟨t,hx.1,hx.2⟩
  refine ⟨p,v,s,u,hr,e,?_,hε⟩
  obtain ⟨P⟩ := Layer.patch_exists hg
  apply confined P s.pos hc hd hN (exp_pos _) one_pos (hb h hh) v.walls v.smooth
    (e.normalized s P)
  intro z hz
  have he : point h z ∈ cover g h := core_mem hg (e.disk s hz).1 _
  refine ⟨he,?_,(normalize_error hg s.pos ha hL v hr e hε.1 he).trans ?_⟩
  · rw [view_eq P he]
    exact (le_abs_self _).trans (divide e.positive (e.near s ha hL u hz))
  exact (mul_le_of_le_one_right hε.1 (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _)))).trans hε.2

namespace Marked
variable (r : Marked g h V f b T m K ε p)
include r

lemma force (hq : q ∈ cover g h) :
    |(height g h f p)⁻¹ * TubeLap.op h V f (chart g h q)| ≤ ε*exp (-b.a*|q.2|) :=
  normalize_error r.step.geo r.step.pos b.apos b.Lpos r.trial r.reach r.peak r.small.1 hq

lemma height_le : g.supNorm f ≤ |height g h f p| * exp ((K+b.a*g.r₀)/h) :=
  height_bound r.step.geo r.step.pos b.apos b.Lpos r.trial r.reach r.peak

lemma amp (hq : q.2 ∈ core g h) (ht : |q.1-p.1| ≤ h*t) :
    |(height g h f p)⁻¹*g.tubeField h f q| ≤ exp (L*t + b.a*(b.B-|q.2|)) := by
  apply divide r.peak.positive
  apply (r.peak.local_bound hq r.step.pos r.scale b.Lpos ht).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub r.bound le_rfl) b.apos.le))) r.peak.positive.le

end Marked

end Tangential.ForcedPeak
