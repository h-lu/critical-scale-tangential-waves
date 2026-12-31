module
public import Proofs.ModeWeak.Domain

/-! Reflected moment identities derived before imposing the weak equation. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeChart ModeWindow ModeCompact ModeScale ModeIntegral ModeAxis
open Wall.Blowup Deformation

open GrowingWeak MovingTest

variable {a η : ℝ} {f r R V W φ ψ : Field} {c : Cells} {q : Line}

lemma mirrored (hf : localForm (jet f)) (hr : Good R) (hψ : Good ψ) :
    ∀ᵐ z, proj ψ (reflect R f) z = 2*proj R f z * proj R ψ z - proj ψ f z := by
  filter_upwards [(val hf).slices] with z hz
  have hi := ((hψ.mul hr).int z).const_mul (2*proj R f z)
  have hj := hz.integrable_mul (hψ.slice z)
  unfold proj
  rw [← integral_const_mul]
  erw [← integral_sub hi hj]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  change reflect R f (s,z) * ψ (s,z) =
    2*proj R f z * (ψ (s,z) * R (s,z)) - f (s,z)*ψ (s,z)
  rw [reflect]
  ring

lemma mirror_pair (hf : localForm (jet f)) (hr : Good R) (hψ : Good ψ) (hs : CompactZ ψ) :
    MovingTest.pair (reflect R f) ψ =
    2*line (proj R f) (proj R ψ) - MovingTest.pair f ψ := by
  have h := weighted_pair (proj_loc (val hf) hr) hr hψ hs
  change _ = 2*line (proj R (jet f).1) (proj R ψ) - _
  rw [← h.2]
  have hi := h.1.const_mul 2
  have hj := (hψ.test hs).int (val hf)
  unfold MovingTest.pair
  rw [← integral_const_mul]
  erw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with p
  simp only [reflect,jet,Pi.mul_apply,transverse]
  ring

lemma mirror_speed (hf : localForm (jet f)) (hu : localForm (jet (reflect R f)))
    (hr : Good R) (hn : ∀ z, proj R R z = 1) :
    speed R (jet (reflect R f)) =ᵐ[volume] speed R (jet f) ∧
    speed (dy R) (jet (reflect R f)) =ᵐ[volume] -speed (dy R) (jet f) := by
  constructor
  · refine speed_unique (weak_proj hu hr) (weak_proj hf hr) ?_
    filter_upwards [mirrored hf hr hr] with z hz
    simp only [jet,hz,hn]
    ring
  refine speed_unique (weak_proj hu hr.y) (weak_proj hf hr.y).neg ?_
  filter_upwards [mirrored hf hr hr.y] with z hz
  simp only [jet,hz,proj_symm R (dy R),proj_normal hr hn,Pi.neg_apply]
  ring

lemma mirror_extra (hf : localForm (jet f)) (hu : localForm (jet (reflect R f)))
    (hr : Good R) (hn : ∀ z, proj R R z = 1) (hv : Moderate V) :
    extra V R (jet f) =ᵐ[volume]
      proj (op V R) (reflect R f) + (2:ℝ) • speed (dy R) (jet (reflect R f)) := by
  filter_upwards [mirrored hf hr (hr.operator hv),(mirror_speed hf hu hr hn).2] with z hz hd
  rw [extra,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz,hd,Pi.neg_apply]
  rw [mul_neg,← sub_eq_add_neg]
  rfl

end Tangential.ModeWeak
