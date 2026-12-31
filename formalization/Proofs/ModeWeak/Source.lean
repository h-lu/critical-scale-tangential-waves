module
public import Proofs.ModeWeak.Restore

/-! Identification of the limiting finite-rank force with the moving test functional. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeChart ModeWindow ModeCompact ModeScale ModeIntegral ModeAxis
open Wall.Blowup Deformation

open GrowingWeak MovingTest

variable {a η : ℝ} {f r R V W φ ψ : Field} {c : Cells} {q : Line}

lemma scale_proj (a : ℝ) (R f : Field) (z : ℝ) : proj (a • R) f z = a * proj R f z := by
  simp only [proj,Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,integral_const_mul]

lemma rhs_eq (V R f : Field) (η : ℝ) (p : Pt) :
    (1-η)*term V R f p = MovingTest.rhs V R η (jet f) p := by
  simp only [term,ModeAxis.source,ModeIntegral.slope,dy_smul,scale_proj,MovingTest.rhs,
    MovingTest.driver,extra,speed,jet,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.mul_apply,smul_eq_mul,transverse]
  ring

lemma source_pair (hf : localForm (jet f)) (hu : localForm (jet (reflect R f)))
    (hr : Good R) (hn : ∀ z, proj R R z = 1) (hv : Moderate V) (η : ℝ)
    (hp : Good φ) (hk : CompactZ φ) :
    (∫ x, (1-η)*term V R f x * φ x) = MovingTest.forcing V R η (jet f) φ := by
  have hl := proj_loc (val hu) (hr.operator hv)
  have ht := speed_loc hu hr.y
  have hi := (hl.add (ht.smul (2:ℝ))).congr (mirror_extra hf hu hr hn hv).symm
  have hq := weighted_pair (proj_loc (val hf) hr) (hr.operator hv) hp hk
  have hd := weighted_pair (speed_loc hf hr) hr.y hp hk
  have he := weighted_pair hi hr hp hk
  rw [MovingTest.forcing,← hq.2,← hd.2,← he.2]
  have pe (u f : Field) : MovingTest.pair u f = ∫ x, (u*f) x := rfl
  simp only [rhs_eq,show ∀ u : Field, ∀ x, u x * φ x = (u*φ) x from fun _ _ => rfl]
  simp only [pe,MovingTest.rhs,MovingTest.driver,smul_mul_assoc,
    show ∀ a b : Field, (a-b)*φ = a*φ-b*φ from fun _ _ => sub_mul ..]
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
  erw [integral_sub' (hq.1.sub (hd.1.smul (2:ℝ))) he.1,integral_sub' hq.1 (hd.1.smul (2:ℝ))]
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]

end Tangential.ModeWeak
