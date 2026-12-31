module
public import Proofs.ModeWeak.Decay
public import Proofs.Wall.Weak

/-! The normalized mode and its reflection have classical first jets in every strip. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeChart ModeWindow ModeCompact ModeScale ModeIntegral ModeAxis
open Wall.Blowup Deformation

open GrowingWeak MovingTest

variable {a η : ℝ} {f r R V W φ ψ : Field} {c : Cells} {q : Line}

structure Member (a : ℝ) (f : Field) : Prop where
  reg : ContDiff ℝ 1 f
  val : Capped a f
  normal : Capped a (dx f)
  tangent : Capped a (dy f)

lemma member (hf : ContDiff ℝ 1 f) (hd : StripDecay f a) : Member a f := by
  refine ⟨hf,fun T => ?_,fun T => ?_,fun T => ?_⟩
  · obtain ⟨C,hC,h⟩ := hd T
    exact ⟨C,hC,fun x hx => (h x hx).1⟩
  · obtain ⟨C,hC,h⟩ := hd T
    exact ⟨C,hC,fun x hx => (h x hx).2.1⟩
  obtain ⟨C,hC,h⟩ := hd T
  exact ⟨C,hC,fun x hx => (h x hx).2.2⟩

namespace Member

lemma form (hf : Member a f) (ha : 0 < a) : localForm (jet f) := by
  intro T ht
  have ho : IsOpen (band T) := isOpen_lt continuous_snd.abs continuous_const
  have hx := (contDiff_dx hf.reg (m:=0) (by simp)).continuous
  have hy := (contDiff_dy hf.reg (m:=0) (by simp)).continuous
  exact ⟨Wall.smooth_weak ho hf.reg.contDiffOn,⟨hf.val.l2 ha hf.reg.continuous T ht,
    hf.normal.l2 ha hx T ht,hf.tangent.l2 ha hy T ht⟩,(hf.val.weighted ha).integrable ha
      (continuous_fst.abs.mul (hf.reg.continuous.pow 2)) T⟩

lemma sub (hf : Member a f) (hr : Member a r) : Member a (f-r) := by
  have h₁ := hf.reg.differentiable one_ne_zero
  have h₂ := hr.reg.differentiable one_ne_zero
  refine ⟨hf.reg.sub hr.reg,hf.val.sub hr.val,?_,?_⟩
  · rw [dx_sub h₁ h₂]; exact hf.normal.sub hr.normal
  rw [dy_sub h₁ h₂]; exact hf.tangent.sub hr.tangent

lemma cut (ha : 0 < a) (hr : Good R) (hq : ContDiff ℝ 1 q) :
    Member a (transverse q * R) := by
  have hs : ContDiff ℝ 1 (transverse q) := hq.comp contDiff_snd
  have ht := hs.differentiable one_ne_zero
  refine ⟨hs.mul (hr.smooth.of_le (by simp)),cut_cap ha hr hq.continuous,?_,?_⟩
  · rw [dx_mul ht hr.diff,dx_transverse,zero_mul,zero_add]
    exact cut_cap ha hr.x hq.continuous
  rw [dy_mul ht hr.diff,dy_transverse]
  exact (cut_cap ha hr (contDiff_one_iff_deriv.mp hq).2).add (cut_cap ha hr.y hq.continuous)

lemma reflected (hf : Member a f) (ha : 0 < a) (hr : Good R)
    (hq : ContDiff ℝ 1 (proj R f)) : Member a (reflect R f) := by
  have h : ContDiff ℝ 1 (fun t => 2*proj R f t) := contDiff_const.mul hq
  exact (cut ha hr h).sub hf

end Member

end Tangential.ModeWeak
