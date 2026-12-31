module
public import Proofs.CylTest.Isolation
public import Proofs.WholeGap.Scale
public import Proofs.Local.Count

/-! Isotropic dilation of distributional periodic jets and strict negative counts. -/
@[expose] public noncomputable section
namespace Tangential.CylStart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear WholeGap

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V U W f u : Field} {T L : ℝ} {v : Jet}


lemma preimage (hr : 0 < r) (he : r*L = T) : scale r ⁻¹' slab T = slab L := by
  ext p
  simp only [mem_preimage,slab,mem_ofPred_eq,mem_Ioo,scale,← he,
    mul_pos_iff_of_pos_left hr,mul_lt_mul_iff_right₀ hr]

lemma slab_meas (T : ℝ) : MeasurableSet (slab T) := measurable_snd measurableSet_Ioo

lemma per (hr : r*L = T) (hp : Period f T) : Period (dilate f r) L := by
  funext x
  simp only [shift,dilate,mul_add,hr]
  exact congrFun hp (r*x.1,r*x.2)

lemma per_mul (hp : Period f T) (a : ℝ) : Period (a • f) T :=
  funext fun x => congrArg (a • ·) (congrFun hp x)

lemma domain (hr : 0 < r) (he : r*L = T) (hv : CellForm (some T) v) :
    CellForm (some L) (zoom r v) := by
  obtain ⟨hw,hc,ht,h₁,h₂,h₃⟩ := hv
  have hi := WholeGap.confined hr (slab_meas T) hc
  rw [preimage hr he] at hi
  exact ⟨WholeGap.weak hr hw,hi,(mul_pos_iff_of_pos_left hr).mp (he.symm ▸ ht),
    per he h₁,per_mul (per he h₂) _,per_mul (per he h₃) _⟩

lemma domain_iff (hr : 0 < r) (he : r*L = T) :
    CellForm (some L) (zoom r v) ↔ CellForm (some T) v := by
  refine ⟨fun hv => ?_,domain hr he⟩
  have h := domain (inv_pos.mpr hr) (show r⁻¹*T = L by rw [← he,inv_mul_cancel_left₀ hr.ne']) hv
  simpa only [show zoom r⁻¹ (zoom r v) = v by
    simpa only [inv_inv] using zoom_back (inv_pos.mpr hr) v] using h

def potential (r : ℝ) (U : Field) : Field := fun x => r^2 * (2*U (scale r x))

lemma mass_change (hr : 0 < r) (he : r*L = T) (v : Jet) :
    CylForm.mass L 1 (zoom r v) = (r^2)⁻¹ * cellMass (some T) v := by
  have hh := WholeGap.mass hr (slab_meas T) v
  rw [preimage hr he] at hh
  simp only [CylForm.mass,Pi.one_apply,one_mul]
  exact hh

lemma form_change (hr : 0 < r) (he : r*L = T) (U : Field) (v : Jet) :
    CylForm.form L 1 (potential r U) (zoom r v) = cellQ (some T) U v := by
  have hh := integral_scaled hr (slab_meas T) (density U v)
  rw [preimage hr he] at hh
  have hd (x : Pt) : 1 * ((zoom r v).2.1 x ^ 2 + (zoom r v).2.2 x ^ 2 / 1 ^ 2 +
      potential r U x * (zoom r v).1 x ^ 2) = r^2 * dilate (density U v) r x := by
    simp only [zoom,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,potential,
      density,dilate,scale]
    ring
  simp only [CylForm.form,Pi.one_apply,hd,integral_const_mul,hh,
    mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]
  rfl

lemma strict (hr : 0 < r) (he : r*L = T) (U : Field) (v : Jet) :
    Below (CellForm (some L)) (CylForm.mass L 1) (CylForm.form L 1 (potential r U)) 0 (zoom r v) ↔
      Negative (some T) U v := by
  rw [Negative,Below,Below,domain_iff hr he,mass_change hr he,form_change hr he,
    mul_pos_iff_of_pos_left (by positivity : 0 < (r^2)⁻¹),zero_mul,zero_mul]

lemma count (hr : 0 < r) (he : r*L = T) (hn : Count ℝ (Negative (some T) U) n) :
    Count ℝ (Below (CellForm (some L)) (CylForm.mass L 1) (CylForm.form L 1 (potential r U)) 0) n := by
  refine ⟨hn.1.map_linear (zoom r) (fun v => (strict hr he U v).mpr),
    fun h => hn.2 (h.map_linear (zoom r⁻¹) fun v hv => ?_)⟩
  rwa [← strict hr he,zoom_back hr]

end Tangential.CylStart
