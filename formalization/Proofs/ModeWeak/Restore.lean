module
public import Proofs.ModeWeak.Moments

/-! Restore the original two test pairings and their integrability from the projected identity. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeChart ModeWindow ModeCompact ModeScale ModeIntegral ModeAxis
open Wall.Blowup Deformation

open GrowingWeak MovingTest

variable {a η : ℝ} {f r R V W φ ψ : Field} {c : Cells} {q : Line}

lemma pairing_int {u : Jet} (hu : localForm u) (hv : Moderate (Deformation.potential c W))
    (hp : Good φ) (hk : CompactZ φ) : Integrable (pairing c W u φ) := by
  have hx := (hp.x.test hk.x).int (fst hu)
  have hy := (hp.y.test hk.y).int (snd hu)
  have hz := ((hp.mul_left hv).test (hk.left _)).int (val hu)
  refine (hx.add hy).add ?_
  apply hz.congr
  filter_upwards with x
  simp only [Pi.mul_apply]
  ring

lemma mirror_test (hr : Good R) (hp : Good φ) (hk : CompactZ φ) :
    Good (reflect R φ) ∧ CompactZ (reflect R φ) := by
  have h := hk.projected hp hr
  have g := hr.mul_left (transverse_growth h)
  have s := compactZ h R
  rw [show reflect R φ = transverse (proj R φ)*R + transverse (proj R φ)*R - φ by
    ext x; simp only [reflect,transverse,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]; ring]
  exact ⟨(g.add g).sub hp,(s.add s).sub hk⟩

lemma restore (hf : localForm (jet f)) (hu : localForm (jet (reflect R f)))
    (hr : Good R) (hn : ∀ z, proj R R z = 1) (hv : Moderate (Deformation.potential c W))
    (hz : ¬ (f =ᵐ[volume] 0))
    (he : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, pairing c W (jet f) φ x) = MovingTest.forcing (Deformation.potential c W) R η (jet f) φ) :
    WeakZero c W R η (jet f,jet (reflect R f)) := by
  refine ⟨hf,hu,EventuallyEq.rfl,hz,fun φ hd hc => ?_⟩
  have hp := good_of_rapid (compact_rapid hd hc)
  have hk := of_compact hc
  obtain ⟨gg,gs⟩ := mirror_test hr hp hk
  refine ⟨pairing_int hf hv hp hk,pairing_int hu hv gg gs,?_⟩
  have hq := hk.projected hp hr
  have hl := proj_loc (val hu) (hr.operator hv)
  have ht := speed_loc hu hr.y
  have hh := he φ hd hc
  erw [MovingTest.forcing,line_congr (mirror_extra hf hu hr hn hv),line_add hl (ht.smul (2:ℝ)) hq,
    line_smul,pairing_eq hf hv hp hk] at hh
  simp only [mean]
  erw [pairing_eq hf hv hp hk,pairing_reflect (v:=(jet f,jet (reflect R f))) hu hv hr hp hk]
  erw [mirror_pair hf hr (hp.operator hv) (hk.operator _),proj_op_line hf hr hp hv hk,pair_op hu hv hr hq,line_congr (mirror_speed hf hu hr hn).1]
  dsimp only [jet] at hh ⊢
  linarith only [hh]

end Tangential.ModeWeak
