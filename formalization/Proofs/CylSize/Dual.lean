module
public import Proofs.CylSize.Area

/-! The radial column gives an explicit test for the size of the phase mode. -/
@[expose] public noncomputable section
namespace Tangential.CylSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylColumns CylStrip

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {v : Pt} {C D T : ℝ} {f k : Field}


def probe (d : Built g c A I₀) (h ρ I δ : ℝ) (v : Pt) :=
  dy ((met d h ρ)⁻¹ * E d h ρ I δ v) + J d h ρ I δ v

lemma Bounds.probe_bound (b : Bounds d h ρ I C) (δ : ℝ) (hv : v = er ∨ v = et) :
    Bound (C+C) (probe d h ρ I δ v) :=
  (b.fields δ v hv).2.2.2.add (b.fields δ v hv).2.1

lemma Bounds.inv (b : Bounds d h ρ I C) (z : CylPath.Path d h ρ I) :
    Smooth (g.ell/h) (met d h ρ)⁻¹ :=
  CylForm.reciprocal (met_smooth d z.pos ρ) fun p => (b.close.1 p).ne'

lemma Bounds.probe_cont (b : Bounds d h ρ I C) (z : Circuit d h ρ I n) (δ : ℝ) (v : Pt) :
    Continuous (probe d h ρ I δ v) :=
  ((b.inv z.toPath).mul (E_period z δ v)).second.reg.continuous.add (J_reg z.toPath δ v).continuous

lemma test_id (z : Circuit d h ρ I n) (b : Bounds d h ρ I C) (δ : ℝ) :
    (∫ x in region (some (g.ell/h)), W d h ρ I δ x) =
      -pair (some (g.ell/h)) (probe d h ρ I δ er) (E d h ρ I δ et) := by
  have hr := b.fields δ er (.inl rfl)
  have ht := b.fields δ et (.inr rfl)
  have hu := form_y z.length ((b.inv z.toPath).mul (E_period z δ er))
    (hr.1.left (inv_bound b.close)) hr.2.2.2
  have hv := form_y z.length (E_period z δ et) ht.1 ht.2.2.1
  have hj := hr.2.1.l2 (J_reg z.toPath δ er).continuous (g.ell/h)
  have hw : W d h ρ I δ =
      (met d h ρ)⁻¹ * E d h ρ I δ er * dy (E d h ρ I δ et) -
        J d h ρ I δ er * E d h ρ I δ et := by
    rw [W,← phase_flux z.toPath,mul_left_comm (E d h ρ I δ er),mul_assoc]
  rw [hw,integral_sub' (hu.valL2.integrable_mul hv.derL2) (hj.integrable_mul hv.valL2),
    probe,pair_add hu.derL2 hj hv.valL2]
  have he := by_parts hu hv
  simp only [pair] at he ⊢
  simp only [Pi.mul_apply] at he ⊢
  linarith only [he]

lemma cauchy_lower (ht : 0 < T) (hf : L2Cell (some T) f) (hk : L2Cell (some T) k)
    (hb : Bound C f) (hc : 0 < C) (hp : T/2 ≤ pair (some T) f k) :
    (1/(4*C^2*volumeFactor)) * T ≤ sqMass (region (some T)) k := by
  have he := pow_le_pow_left₀ (half_pos ht).le
    ((hp.trans (le_abs_self _)).trans (pair_abs_le hf hk)) 2
  rw [mul_pow,massNorm_sq,massNorm_sq,pair_self,pair_self] at he
  have hs : 0 ≤ sqMass (region (some T)) k := integral_nonneg fun x => sq_nonneg _
  have ha := he.trans (mul_le_mul_of_nonneg_right (hb.square ht) hs)
  have hv := factor_pos
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [ha]

end Tangential.CylSize
