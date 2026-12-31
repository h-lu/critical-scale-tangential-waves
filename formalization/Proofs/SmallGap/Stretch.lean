module
public import Proofs.SmallGap.Tangent
public import Proofs.Local.Count

/-! Return the transverse estimate to the physical period, retaining the Jacobian and the changed derivative weight. -/
@[expose] public noncomputable section
namespace Tangential.SmallGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap
open HalfGap

variable {c : Cells} {T r a d : ℝ} {v : Jet} {U X : Field}

lemma ae_mul (hr : 0 < r) :
    QuasiMeasurePreserving (fun z : ℝ => r*z) volume volume := by
  refine ⟨(show Measurable (fun z : ℝ => r*z) from measurable_const.mul measurable_id).aemeasurable,?_⟩
  have h := Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
  simp only [smul_eq_mul] at h
  rw [h]
  exact Measure.smul_absolutelyContinuous

lemma orth_back {L b : ℝ} {f : Field} (hr : 0 < r) (he : r*L = T) (hb : b ≠ 0)
    (ho : Orth (slab L) (b • stretch r X) f) :
    Orth (slab T) X (stretch r⁻¹ f) := by
  filter_upwards [(ae_mul (inv_pos.mpr hr)).ae ho] with z hz hm
  have hm' : 0 < z ∧ z < T := hm
  have hl : (0,r⁻¹*z) ∈ slab L := by
    refine ⟨mul_pos (by positivity) hm'.1,?_⟩
    rw [inv_mul_lt_iff₀ hr,he]
    exact hm'.2
  specialize hz hl
  simp only [Pi.smul_apply,smul_eq_mul,stretch_apply,mul_inv_cancel_left₀ hr.ne',
    mul_assoc,integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hb

lemma compare (hr : 0 < r) (hs : r ≤ 1) (he : r*T = c.LStar)
    (hc : c.Lines) (hm : Matched U) (hv : CellForm (some c.LStar) v)
    (h : ∀ p, 2*r^2*c.lower p.1 + (a-r^2*d) ≤ 2*U p)
    (hg : d * cellMass (some c.LStar) v ≤ cellQ (some c.LStar) (liftLine c.lower) v) :
    a * cellMass (some T) (stretchJet r v) ≤ cellQ (some T) U (stretchJet r v) := by
  let f := density (liftLine c.lower) v
  have hi : IntegrableOn (stretch r f) (region (some T)) := by
    have ht : Integrable f (Measure.map (stretchPt r) (volume.restrict (region (some T)))) := by
      rw [map_stretch hr he]
      exact (hv.int_density hc.2.1.lift).smul_measure ENNReal.ofReal_ne_top
    exact ht.comp_measurable (measurable_stretch r)
  have hp : r^2 * (∫ x in region (some T), stretch r f x) +
      (a-r^2*d) * cellMass (some T) (stretchJet r v) ≤ cellQ (some T) U (stretchJet r v) := by
    have hw := hv.stretch hr he
    rw [cellMass,sqMass,q_eq,← integral_const_mul,← integral_const_mul,
      ← integral_add (hi.const_mul _) (hw.int_mass.const_mul _)]
    apply integral_mono ((hi.const_mul _).add (hw.int_mass.const_mul _)) (hw.int_density hm)
    intro p
    change r^2 * (1 * ((stretch r v.2.1 p)^2 + (stretch r v.2.2 p)^2) +
        2*c.lower p.1 * (stretch r v.1 p)^2) + (a-r^2*d)*(stretch r v.1 p)^2 ≤
      1*((stretch r v.2.1 p)^2+(r * stretch r v.2.2 p)^2) + 2*U p*(stretch r v.1 p)^2
    have h1 : r^2 ≤ 1 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right (h p) (sq_nonneg (stretch r v.1 p)),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (stretch r v.2.1 p))]
  have hmass : cellMass (some T) (stretchJet r v) = r⁻¹ * cellMass (some c.LStar) v := by
    unfold cellMass sqMass
    rw [show (fun x => (stretchJet r v).1 x ^ 2) = stretch r (fun x => v.1 x^2) by ext; rfl]
    exact integral_stretch hr (map_stretch hr he) _
  rw [q_eq] at hg
  rw [integral_stretch hr (map_stretch hr he),hmass] at hp
  rw [hmass]
  unfold f at hp
  linarith only [hp,mul_le_mul_of_nonneg_left hg (show 0 ≤ r^2*r⁻¹ by positivity)]

lemma transfer {F : Field} (hr : 0 < r) (hs : r ≤ 1) (he : r*T = c.LStar)
    (hc : c.Lines) (hm : Matched (c.U (stretch r F))) (hv : CellForm (some T) v)
    (ht : ∃ b : ℝ, b ≠ 0 ∧ dy F = b • X)
    (ho : Orth (slab T) (dy (stretch r F)) v.1)
    (h : ∀ p, 2*r^2*c.lower p.1 + (a-r^2*d) ≤ 2*c.U (stretch r F) p)
    (hg : ∀ u, CellForm (some c.LStar) u → Orth (slab c.LStar) X u.1 →
      d * cellMass (some c.LStar) u ≤ cellQ (some c.LStar) (liftLine c.lower) u) :
    a * cellMass (some T) v ≤ cellQ (some T) (c.U (stretch r F)) v := by
  obtain ⟨b,hb,hb'⟩ := ht
  rw [dy_stretch,hb',map_smul,smul_smul] at ho
  have hu := hv.stretch (inv_pos.mpr hr) (show r⁻¹*c.LStar = T by
    rw [← he,inv_mul_cancel_left₀ hr.ne'])
  have he' := compare hr hs he hc hm hu h
    (hg _ hu (orth_back hr he (mul_ne_zero hr.ne' hb) ho))
  rwa [stretchJet_back hr] at he'

end Tangential.SmallGap

