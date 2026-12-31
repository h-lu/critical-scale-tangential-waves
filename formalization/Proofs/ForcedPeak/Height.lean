module
public import Proofs.WindowTest.Center

/-! Estimate on the height of a marked peak for a field with small global error. -/
@[expose] public noncomputable section
namespace Tangential.ForcedPeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModePeak ModeDecay TubeMeasure ModeBounds Wall

variable {g : Geometry} {b : ℝ} {h c C a L K M D S t ε m y : ℝ}
  {f V : Field} {p q : Pt} {T : Line}


def Reach (g : Geometry) (T : Line) (m K : ℝ) :=
  ∀ y, ∃ z, SameAngle g.ell y z ∧ cost T m z ≤ K

lemma reach (hg : g.Admissible) (hs : Scale T L) (hL : 0 < L) (m : ℝ) :
    Reach g T m (L*g.ell) := by
  intro y
  obtain ⟨z,hz,ht,_⟩ := hs.reduce hg m y
  exact ⟨z,ht,hs.bound hL hz⟩

def margin (g : Geometry) (a L : ℝ) := L*g.ell+a*g.r₀+1

structure Trial (g : Geometry) (h : ℝ) (V f : Field) (c C a L K ε : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f g.closed
  nonzero : ∃ x ∈ g.Ω, f x ≠ 0
  walls : Walls g h V c C
  outer : Outer g h f (margin g a L)
  error : ∀ x ∈ g.Ω, |TubeLap.op h V f x| ≤
    g.supNorm f * (ε * exp (-(K+2*a*g.r₀)/h))

lemma attained (hg : g.Admissible) (hs : ContDiffOn ℝ ∞ f g.closed) :
    ∃ p ∈ g.closed, |f p| = g.supNorm f ∧ ∀ x ∈ g.closed, |f x| ≤ |f p| := by
  obtain ⟨p,hp,hm⟩ := hg.compact.exists_isMaxOn hg.connected.nonempty.closure hs.continuousOn.abs
  exact ⟨p,hp,(show IsGreatest ((fun x => |f x|) '' g.closed) (|f p|) from
    ⟨⟨p,hp,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact hm hx⟩).csSup_eq.symm,fun _ hx => hm hx⟩

lemma upper (hg : g.Admissible) (hs : ContDiffOn ℝ ∞ f g.closed)
    (x : Pt) (hx : x ∈ g.closed) : |f x| ≤ g.supNorm f := by
  obtain ⟨p,_,he,hm⟩ := attained hg hs
  exact (hm x hx).trans_eq he

lemma height_bound (hg : g.Admissible) (hh : 0 < h) (ha : 0 < a) (hL : 0 < L)
    (v : Trial g h V f c C a L K ε) (hr : Reach g T m K) (e : Peak g h f a T m p) :
    g.supNorm f ≤ |height g h f p| * exp ((K + a*g.r₀)/h) := by
  have hd : 0 < margin g a L := by
    have := hg.length
    have := hg.tubular.1
    unfold margin; positivity
  obtain ⟨q,hq,_,hb⟩ := supremum hg hh hd v.outer v.smooth v.nonzero
  obtain ⟨x,hx,hf,_⟩ := attained hg v.smooth
  obtain ⟨z,hz,ht⟩ := hr q.1
  have he : g.tubeField h f q = g.tubeField h f (z,q.2) := congrArg f (orbit hg hz)
  rw [← hf]
  apply (hb x hx).trans
  rw [he]
  apply (e.transfer (z:=(z,q.2)) hq).trans
  apply mul_le_mul_of_nonneg_left _ e.positive.le
  apply exp_le_exp.mpr
  rw [div_add',div_le_div_iff_of_pos_right hh] <;> [skip; exact hh.ne']
  have ha' : h*|p.2| ≤ g.r₀ := by
    rw [← abs_of_pos hh,← abs_mul]
    exact e.central.le.trans (by linarith [hg.tubular.1])
  dsimp only
  have hp : 0 ≤ cost T m p.1 := abs_nonneg _
  nlinarith only [ht,hp,mul_le_mul_of_nonneg_left ha' ha.le,
    mul_nonneg (mul_nonneg ha.le (abs_nonneg q.2)) hh.le]

lemma normalize_error (hg : g.Admissible) (hh : 0 < h) (ha : 0 < a) (hL : 0 < L)
    (v : Trial g h V f c C a L K ε) (hr : Reach g T m K) (e : Peak g h f a T m p)
    (hε : 0 ≤ ε) (hq : q ∈ cover g h) :
    |(height g h f p)⁻¹ * TubeLap.op h V f (chart g h q)| ≤ ε*exp (-a*|q.2|) := by
  apply divide e.positive
  apply (v.error _ (zone_subset hg (maps hg hq))).trans
  apply (mul_le_mul_of_nonneg_right (height_bound hg hh ha hL v hr e) (by positivity)).trans
  rw [mul_assoc, mul_left_comm (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ e.positive.le
  apply mul_le_mul_of_nonneg_left _ hε
  apply exp_le_exp.mpr
  have hx : |h*q.2| < g.r₀ := hq
  rw [abs_mul,abs_of_pos hh] at hx
  rw [← add_div,div_le_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_left hx.le ha.le]

end Tangential.ForcedPeak
