module
public import Proofs.Transverse.Orth

/-! Confinement of the transverse component on every strip and after tangential localization. -/
@[expose] public noncomputable section
namespace Tangential.Transverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux

structure Regular (f : Field) : Prop where
  smooth : ContDiff ℝ ∞ f
  val : OnStrips f
  x : OnStrips (dx f)
  y : OnStrips (dy f)
  weight : OnStrips (normalWeight*f)

variable {R V U f g F : Field} {η : ℝ} {u : Jet} {p : Line}

lemma regular_good (hf : Good f) : Regular f := by
  refine ⟨hf.smooth,hf.on_strips,hf.x.on_strips,hf.y.on_strips,fun T hT => ?_⟩
  have hx := (hf.mul_left (g:=Prod.fst) (Rates.higher_x Unit)).on_strips T hT
  have hh := (hx.integrable_mul (hf.on_strips T hT)).abs
  refine (memLp_two_iff_integrable_sq ((show Continuous normalWeight by
    unfold normalWeight; fun_prop).mul hf.smooth.continuous).aestronglyMeasurable).mpr ?_
  simpa only [Pi.mul_apply,normalWeight,mul_pow,sq_sqrt (abs_nonneg _),abs_mul,
    mul_assoc,← sq,abs_pow,sq_abs] using hh

lemma regular_realized (h : Reduced V R η u) (k : Realizes V R η u F) : Regular F := by
  have hh := k.strips h
  refine ⟨k.smooth,hh.1,hh.2.1,hh.2.2,?_⟩
  have he : normalWeight*u.1 =ᵐ[volume] normalWeight*F := EventuallyEq.rfl.mul k.val
  exact on_strips_congr (fun T hT => (confined_iff.mp (h.form T hT).2).2) he

lemma Regular.sub (hf : Regular f) (hg : Regular g) : Regular (f-g) := by
  have hd := hf.smooth.differentiable (by simp)
  have he := hg.smooth.differentiable (by simp)
  refine ⟨hf.smooth.sub hg.smooth,fun T ht => (hf.val T ht).sub (hg.val T ht),?_,?_,?_⟩
  · rw [dx_sub hd he]; exact fun T ht => (hf.x T ht).sub (hg.x T ht)
  · rw [dy_sub hd he]; exact fun T ht => (hf.y T ht).sub (hg.y T ht)
  rw [mul_sub]; exact fun T ht => (hf.weight T ht).sub (hg.weight T ht)

lemma regular_off (h : Reduced V R η u) (k : Realizes V R η u F) : Regular (off R F) := by
  rw [off,k.projected h h.axis]
  exact (regular_realized h k).sub (regular_good (mult_good h.axis (h.smooth h.axis).1))

lemma dx_cut (hf : Differentiable ℝ f) (hp : compactLine p) :
    dx (transverse p * f) = transverse p * dx f := by
  have ht : Differentiable ℝ (transverse p) := (hp.1.comp contDiff_snd).differentiable (by simp)
  rw [dx_mul ht hf,dx_transverse,zero_mul,zero_add]

lemma dy_cut (hf : Differentiable ℝ f) (hp : compactLine p) :
    dy (transverse p * f) = transverse (deriv p)*f + transverse p * dy f := by
  have ht : Differentiable ℝ (transverse p) := (hp.1.comp contDiff_snd).differentiable (by simp)
  rw [dy_mul ht hf,dy_transverse]

lemma Regular.cut (hf : Regular f) (hp : compactLine p) :
    CellForm none (jet (transverse p*f)) := by
  have ht : ContDiff ℝ ∞ (transverse p) := hp.1.comp contDiff_snd
  refine ⟨jet_weak ((ht.mul hf.smooth).of_le (by simp)),?_,trivial⟩
  rw [region,confined_iff]
  simp only [SquareJet,jet,Measure.restrict_univ,dx_cut (hf.smooth.differentiable (by simp)) hp,
    dy_cut (hf.smooth.differentiable (by simp)) hp,mul_left_comm normalWeight (transverse p)]
  exact ⟨⟨cut_mem hf.val hp,cut_mem hf.x hp,(cut_mem hf.val hp.der).add (cut_mem hf.y hp)⟩,
    cut_mem hf.weight hp⟩

end Tangential.Transverse

