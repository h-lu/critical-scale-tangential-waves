module
public import Proofs.Inertia.Count
public import Proofs.Inertia.Positive

/-! Homogeneity and inertia rules on the exact doubled domains. -/
@[expose] public noncomputable section
namespace Tangential.Inertia
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap
open Floquet DeformMove

variable {c : Cells} {Z W U : Field} {T β η : ℝ} {u v : CJet}

lemma real_laws (hz : UnitFrame W Z) (U : Field) (hη : η ∈ Icc (0:ℝ) 1) :
    Laws ℝ (planeD Z) planeMass (realQ U η) := by
  refine ⟨plane_add hz,plane_scalar,?_,?_,fun hx => real_positive hη hx⟩
  · intro v _ a
    simp only [planeMass,Prod.smul_fst,sqMass,Pi.smul_apply,smul_eq_mul,mul_pow,
      Real.norm_eq_abs,sq_abs,integral_const_mul]
  · intro v _ a
    simp only [realQ,Prod.smul_fst,Prod.smul_snd,cellQ_smul,Real.norm_eq_abs,sq_abs,mean]
    ring

lemma dot_smul (z : ℂ) (f : CField) (p : Pt) :
    dot (z • f) (z • f) p = ‖z‖^2 * dot f f p := by
  rw [dot_sq,dot_sq,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]

lemma mass_smul (hv : TwistDomain T β v) (z : ℂ) :
    twistMass T (z • v) = ‖z‖^2 * twistMass T v := by
  rw [mass_dot (hv.smul z),mass_dot hv,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (dot_smul _ _))

lemma form_smul (hu : Matched U) (hv : TwistDomain T β v) (z : ℂ) :
    twistQ T U (z • v) = ‖z‖^2 * twistQ T U v := by
  rw [← E_self hu (hv.smul z),← E_self hu hv,E,E,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Floquet.pairing,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Pi.mul_apply,dot_smul]
  ring

lemma complex_laws (hz : UnitFrame W Z) (hu : Matched U) (T β : ℝ)
    (hη : η ∈ Icc (0:ℝ) 1) :
    Laws ℂ (twistD T β Z) (cMass T) (complexQ T U η) := by
  refine ⟨twist_add hz,twist_scalar hz,fun hv z => mass_smul hv.1 z,?_,
    fun hx => complex_positive hη hx⟩
  intro v hv z
  rw [complexQ,complexQ,Prod.smul_fst,Prod.smul_snd,form_smul hu hv.1,form_smul hu hv.2.1]
  unfold mean
  ring

lemma wave_exclusion (hc : c.Planar) (hw : Wave c.upper W T) (hz : Frame (dy W) Z)
    (hη : η ∈ Icc (0:ℝ) 1) (β : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ¬ Directions ℂ (Below (twistD T β Z) (cMass T) (complexQ T (c.U W) η) d) 3 := by
  obtain ⟨F,P,h⟩ := hc.1.valley_path
  have hε := sub_pos.mpr (h.all_waves hw).1.2
  obtain ⟨d,hd,_,he⟩ := pairs hc hε
  exact ⟨d,hd,complex_gap (he hw (by rw [sub_sub_cancel]) hz hη) β⟩

lemma pulse_exclusion (hc : c.Planar) (hz : Frame (dy c.Q) Z) (hη : η ∈ Icc (0:ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ ¬ Directions ℝ (Below (planeD Z) planeMass (realQ (c.U c.Q) η) d) 3 := by
  obtain ⟨d,hd,he,_⟩ := pairs hc one_pos
  exact ⟨d,hd,real_gap (he hz hη)⟩

end Tangential.Inertia

