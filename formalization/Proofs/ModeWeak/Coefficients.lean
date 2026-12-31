module
public import Proofs.ModeWeak.Source
public import Proofs.SectionJets.Basic
public import Proofs.GrowingFull

/-! Moving test bounds include the two stationary line cells. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeChart ModeWindow ModeCompact ModeScale ModeIntegral ModeAxis
open Wall.Blowup Deformation

open GrowingWeak MovingTest

variable {a η : ℝ} {f r R V W φ ψ : Field} {c : Cells} {q : Line}

lemma coefficients (hc : c.Planar) (hw : Matched (c.U W)) (hr : Direction c W R) :
    Moderate (Deformation.potential c W) ∧ Good R := by
  obtain ⟨r,hp⟩ := SectionJets.pick hc hw
  have hU := hr.unique (hp.direction hc.1) hc hw
  rw [hU]
  have hl {r : Field} (h : SmoothRapid r) : Good (rescaled c r) :=
    good_of_rapid (fun n => (h n).rescale _ hc.1.unitScale_pos)
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨h,k⟩
  · rw [show Deformation.potential c 0 = liftLine c.V by
      ext x; simp [Deformation.potential,Cells.normalized,liftLine]]
    exact ⟨hc.1.V_growth,hl (SectionJets.lines_decay hc.1).1⟩
  · exact ⟨potential_moderate hc.1 (hc.1.deficit.lift hc.1.isUpper.continuous),
      hl (SectionJets.lines_decay hc.1).2⟩
  exact ⟨potential_moderate hc.1 h,good_direction hc.1 h k.varies (hU ▸ hr)⟩

lemma continuous_potential (hv : Moderate V) : Continuous V :=
  ((hv 0).1 ()).continuous

lemma tested_pairing (hf : localForm (jet f)) (hu : localForm (jet (reflect R f)))
    (hr : Good R) (hn : ∀ z, proj R R z = 1) (hv : Moderate (Deformation.potential c W))
    (ht : Continuous (term (Deformation.potential c W) R f)) (hc : Continuous f)
    (hp : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (he : (∫ p, (Deformation.potential c W p * f p - (1-η)*term (Deformation.potential c W) R f p) * φ p) =
      -(∫ p, dx f p * dx φ p) - (∫ p, dy f p * dy φ p)) :
    (∫ x, pairing c W (jet f) φ x) = MovingTest.forcing (Deformation.potential c W) R η (jet f) φ := by
  have hg := good_of_rapid (compact_rapid hp hk)
  have hs := of_compact hk
  have hx := (hg.x.test hs.x).int (fst hf)
  have hy := (hg.y.test hs.y).int (snd hf)
  have hi := int_product_test ((continuous_potential hv).mul hc) hp.continuous hk
  have hj := int_product_test ((continuous_const (y:=1-η)).mul ht) hp.continuous hk
  simp only [sub_mul _ _ (φ _)] at he
  erw [integral_sub hi hj,source_pair hf hu hr hn hv η hg hs] at he
  simp only [pairing,jet]
  erw [integral_add (hx.add hy) hi,integral_add hx hy]
  simp only [jet,Pi.mul_apply] at he ⊢
  linarith only [he]

end Tangential.ModeWeak
