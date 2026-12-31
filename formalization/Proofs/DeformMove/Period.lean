module
public import Proofs.DeformMove.Slide

/-! Independence of the origin for the complex mass and both parts of the deformed energy. -/
@[expose] public noncomputable section
namespace Tangential.DeformMove
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open WholeGap DeformGap Deformation
open Floquet

variable {c : Cells} {Z W U : Field} {T β a : ℝ} {v : CJet}

lemma mass_dot (h : TwistDomain T β v) :
    twistMass T v = ∫ p in slab T, dot v.1 v.1 p := by
  rw [integral_dot h.l2 h.l2,pair_self,pair_self]
  rfl

lemma slide_mass (h : TwistDomain T β v) (a : ℝ) : twistMass T (cSlide a v) = twistMass T v := by
  rw [mass_dot (slide_domain h a),mass_dot h]
  exact ((dot_period h.2.1 h.2.1).shift_int h.1 (dot_int h.l2 h.l2) a).2

lemma c_slide_q (h : TwistDomain T β v) (hp : Period U T)
    (hu : Matched U) (hs : Matched (shift U a)) :
    twistQ T (shift U a) (cSlide a v) = twistQ T U v := by
  have he : Period (Floquet.pairing U v v) T := by
    have hx := dot_period h.2.2.1 h.2.2.1
    have hy := dot_period h.2.2.2.1 h.2.2.2.1
    have hw := hp.mul (dot_period h.2.1 h.2.1)
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hx hy) (congrArg ((2:ℝ) • ·) hw)
  rw [← E_self hs (slide_domain h a),← E_self hu h]
  exact (he.shift_int h.1 (pairing_int hu h h) a).2

lemma complex_slide (hp : Period U T) (hu : Matched U) (hs : Matched (shift U a))
    (Z : Field) (η β : ℝ) :
    Change ((cSlide a).prodCongr (cSlide a))
      (twistD T β Z) (cMass T) (complexQ T U η)
      (twistD T β (shift Z a)) (cMass T) (complexQ T (shift U a) η) 1 := by
  refine ⟨one_pos,fun v => ?_,fun v hv => ?_,fun v hv => ?_⟩
  · refine and_congr (slide_iff a) (and_congr (slide_iff a) ?_)
    exact and_congr (shift_link (Z:=Z) (f:=(reJet v.1).1) (g:=(reJet v.2).1) a)
      (shift_link (Z:=Z) (f:=(imJet v.1).1) (g:=(imJet v.2).1) a)
  · rw [one_mul]
    exact slide_mass hv.1 a
  · exact congrArg₂ (mean η) (c_slide_q hv.1 hp hu hs) (c_slide_q hv.2.1 hp hu hs)

def realMap (hc : c.Lines) (a : ℝ) : Double ≃ₗ[ℝ] Double :=
  ((slide a).prodCongr (slide a)).trans ((size hc.unitScale_pos).prodCongr (size hc.unitScale_pos))

def complexMap (hc : c.Lines) (a : ℝ) : CDouble ≃ₗ[ℂ] CDouble :=
  ((cSlide a).prodCongr (cSlide a)).trans
    ((cSize hc.unitScale_pos).prodCongr (cSize hc.unitScale_pos))

lemma real_change (hc : c.Lines) (Z W : Field) (a η : ℝ) :
    Change (realMap hc a) (planeD Z) planeMass (realQ (c.U W) η)
      (planeD (rescaled c (shift Z a))) planeMass (planeQ c (shift W a) η) (c.unitScale^2)⁻¹ := by
  have ht := (real_slide Z (c.U W) a η).trans (real_size hc (shift Z a) (shift W a) η)
  rwa [mul_one] at ht

lemma complex_change (hc : c.Lines) (hw : Wave c.upper W T) (Z : Field) (a η β : ℝ) :
    Change (complexMap hc a) (twistD T β Z) (cMass T) (complexQ T (c.U W) η)
      (twistD (√c.v₀*T) β (rescaled c (shift Z a))) (cMass (√c.v₀*T))
      (cQ c (shift W a) (√c.v₀*T) η) (c.unitScale^2)⁻¹ := by
  have he : c.unitScale * (√c.v₀*T) = T := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hc.v₀_pos).ne' T
  have hp : Period (c.U W) T := congrArg (liftLine c.upper - ·) hw.2.2.1
  have hu := (hc.matched_iff _).mpr (Or.inr hw.1)
  have hs : Matched (shift (c.U W) a) := (hc.matched_iff _).mpr (Or.inr (hw.1.shift a))
  have ht := (complex_slide hp hu hs Z η β).trans (complex_size hc he (shift Z a) (shift W a) η β)
  rwa [mul_one] at ht

end Tangential.DeformMove

