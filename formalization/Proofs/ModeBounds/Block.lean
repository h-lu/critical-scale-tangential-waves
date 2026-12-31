module
public import Proofs.ModeBounds.Action

/-! A common rate and bound for the finite collection of profiles in the projected equations. -/
@[expose] public noncomputable section
namespace Tangential.ModeBounds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource TubeWeak ReflectLift Rates ModeDecay
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s : ℝ} {f r R V : Field}
  {l : Steps} {F G H U T W : Solutions} {A : ℝ → Field} {cell : Cells}

def Estimate (a C : ℝ) (r : Field) := ∀ p, |r p| ≤ C * exp (-a*|p.2|)

lemma Estimate.mono {D : ℝ} (hf : Estimate a C r) (hC : 0 < C) (hab : b ≤ a)
    (hD : C ≤ D) : Estimate b D r := fun p =>
  ((hf p).trans (reduce hab hC _)).trans (mul_le_mul_of_nonneg_right hD (exp_pos _).le)

lemma Estimate.bound (hf : Estimate a C r) (ha : 0 < a) (hC : 0 < C) (p : Pt) :
    |r p| ≤ C :=
  (hf p).trans (mul_le_of_le_one_right hC.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _))))

structure Block (g : Geometry) (h : ℝ) (V : Field) (a C : ℝ) (r : Field) : Prop where
  base : Estimate a C r
  velocity : Estimate a C (TubeLap.B g h r)
  action : Estimate a C (TubeLap.D g h V r)

lemma Block.mono {D : ℝ} (hf : Block g h V a C r) (hC : 0 < C) (hab : b ≤ a)
    (hD : C ≤ D) : Block g h V b D r :=
  ⟨hf.base.mono hC hab hD,hf.velocity.mono hC hab hD,hf.action.mono hC hab hD⟩

lemma Block.neg (hf : Block g h V a C r) : Block g h V a C (-r) := by
  have hv : TubeLap.B g h (-r) = -TubeLap.B g h r := by
    funext p
    simp only [TubeLap.B,dx_neg,Pi.neg_apply]
    ring
  have hw : TubeLap.D g h V (-r) = -TubeLap.D g h V r := by
    funext p
    simp only [TubeLap.D,dx_neg,dy_neg,Pi.neg_apply]
    ring
  refine ⟨?_,?_,?_⟩
  · simpa only [Estimate,Pi.neg_apply,abs_neg] using hf.base
  · simpa only [hv,Estimate,Pi.neg_apply,abs_neg] using hf.velocity
  · simpa only [hw,Estimate,Pi.neg_apply,abs_neg] using hf.action

lemma block (hg : g.Admissible) (v : ∀ n, SmallStep g (l n))
    (hb : ∀ n, Setup g (l n) (T n)) (hr : ∀ n, TubeLap.Profile g (l n) (F n))
    (hj : Jets (fun n => fast (l n) (F n)))
    (hv : ∀ n, Walls g (l n) (W n) c C) (hC : 0 < C) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ᶠ n in atTop, Block g (l n) (W n) a K (F n) := by
  have hl (n : ℕ) := (v n).pos
  obtain ⟨a,M,ha,hM,h₁⟩ := unscale hl hj.base
  obtain ⟨b,N,hb',hN,h₂⟩ := unscale hl (velocity hg v hr hj).base
  obtain ⟨d,L,hd,hL,h₃⟩ := unscale hl (action hg v hb hr hj hv hC)
  refine ⟨min a (min b d),M+N+L,by positivity,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃] with n hu hw hx
  exact ⟨Estimate.mono hu hM (min_le_left ..) (by linarith),
    Estimate.mono hw hN (le_trans (min_le_right ..) (min_le_left ..)) (by linarith),
    Estimate.mono hx hL (le_trans (min_le_right ..) (min_le_right ..)) (by linarith)⟩

structure Bundle (g : Geometry) (h : ℝ) (R V : Field) (a C : ℝ) : Prop where
  section_est : Block g h V a C R
  speed_est : Block g h V a C (TubeLap.B g h R)

lemma bundle (hg : g.Admissible) (v : ∀ n, SmallStep g (l n))
    (hb : ∀ n, Setup g (l n) (T n)) (hr : g.Sections cell A l U T)
    (hv : ∀ n, Walls g (l n) (W n) c C) (hC : 0 < C) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ᶠ n in atTop, Bundle g (l n) (T n) (W n) a K := by
  have hj := section_jets hb hr
  have h₀ (n : ℕ) := TubeLap.base (hb n)
  obtain ⟨a,M,ha,hM,h₁⟩ := block hg v hb h₀ hj hv hC
  obtain ⟨b,N,hd,hN,h₂⟩ := block hg v hb (fun n => (h₀ n).velocity (hb n))
    (velocity hg v h₀ hj) hv hC
  refine ⟨min a b,M+N,lt_min ha hd,add_pos hM hN,?_⟩
  filter_upwards [h₁,h₂] with n hu hw
  exact ⟨hu.mono hM (min_le_left ..) (by linarith),hw.mono hN (min_le_right ..) (by linarith)⟩

end Tangential.ModeBounds
