module
public import Proofs.Local.Pullback

/-! Exact transfer of the strict count, including both directions on
representatives and the Jacobian in both quadratic integrals. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory
variable {T L r k : ℝ} {v : Jet} {c : Cells} {f : Field}

lemma stretchJet_inv (hr : 0 < r) (v : Jet) :
    stretchJet r⁻¹ (stretchJet r v) = v := by
  change (stretch r⁻¹ (stretch r v.1),stretch r⁻¹ (stretch r v.2.1),
    r⁻¹ • stretch r⁻¹ (r • stretch r v.2.2)) = _
  rw [map_smul,stretch_inv hr,stretch_inv hr,stretch_inv hr,inv_smul_smul₀ hr.ne']

lemma stretchJet_back (hr : 0 < r) (v : Jet) :
    stretchJet r (stretchJet r⁻¹ v) = v := by
  simpa only [inv_inv] using stretchJet_inv (inv_pos.mpr hr) v

lemma form_stretch_iff (hr : 0 < r) (he : r*L = T) :
    CellForm (some L) (stretchJet r v) ↔ CellForm (some T) v := by
  refine ⟨fun h => ?_,fun h => h.stretch hr he⟩
  simpa only [stretchJet_inv hr] using h.stretch (inv_pos.mpr hr)
    (show r⁻¹*T = L by rw [← he,inv_mul_cancel_left₀ hr.ne'])

def angleDensity (V : Line) (f : Field) (k : ℝ) (v : Jet) : Field := fun x =>
  v.2.1 x ^ 2 + k^2 * v.2.2 x ^ 2 + (2*V x.1-2*f x) * v.1 x ^ 2

def angleForm (V : Line) (f : Field) (k : ℝ) (v : Jet) :=
  ∫ x in slab tau, angleDensity V f k v x

lemma angular_count_iff (hk : 0 < k) (v : Jet) :
    Negative (some (tau/k)) (c.U (stretch k f)) (stretchJet k v) ↔
      Below (CellForm (some tau)) (cellMass (some tau)) (angleForm c.upper f k) 0 v := by
  have he : k * (tau/k) = tau := mul_div_cancel₀ _ hk.ne'
  have hm : cellMass (some (tau/k)) (stretchJet k v) = k⁻¹ * cellMass (some tau) v := by
    unfold cellMass sqMass
    rw [show (fun x => (stretchJet k v).1 x ^ 2) = stretch k (fun x => v.1 x^2) by
       ext p; rfl]
    exact integral_stretch hk (map_stretch hk he) _
  have hneg (z : ℝ) : k⁻¹ * z < 0 ↔ z < 0 := by
    simpa only [mul_zero] using
      (show k⁻¹ * z < k⁻¹ * 0 ↔ z < 0 from mul_lt_mul_iff_right₀ (inv_pos.mpr hk))
  have hd : density (c.U (stretch k f)) (stretchJet k v) =
      stretch k (angleDensity c.upper f k v) := by
    ext p
    change 1 * (stretch k v.2.1 p ^ 2 + (k * stretch k v.2.2 p) ^ 2) +
      2 * (c.upper p.1 - stretch k f p) * stretch k v.1 p ^ 2 = _
    simp only [stretch_apply,angleDensity]
    ring
  rw [Negative,Below,Below,form_stretch_iff hk he,hm,q_eq,hd,
    integral_stretch hk (map_stretch hk he),zero_mul,zero_mul,
    mul_pos_iff_of_pos_left (inv_pos.mpr hk),hneg]
  rfl

lemma Directions.map_linear {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] {P : E → Prop} {Q : F → Prop} {n : ℕ}
    (h : Directions ℝ P n) (A : E →ₗ[ℝ] F) (he : ∀ v, P v → Q (A v)) :
    Directions ℝ Q n := by
  obtain ⟨v,hv⟩ := h
  refine ⟨fun i => A (v i),fun a ha => ?_⟩
  simpa only [map_sum,map_smul] using he _ (hv a ha)

lemma angular_count (hk : 0 < k) {n : ℕ}
    (h : Count ℝ (Negative (some (tau/k)) (c.U (stretch k f))) n) :
    Count ℝ (Below (CellForm (some tau)) (cellMass (some tau)) (angleForm c.upper f k) 0) n := by
  refine ⟨h.1.map_linear (stretchJet k⁻¹) (fun v hv => ?_),fun hc =>
    h.2 (hc.map_linear (stretchJet k) (fun v => (angular_count_iff hk v).mpr))⟩
  rw [← angular_count_iff hk,stretchJet_back hk]
  exact hv

end Tangential
