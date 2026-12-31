module
public import Proofs.CylSize.Uniform

/-! Integrating the signed section identity over an arbitrary closed long orbit. -/
@[expose] public noncomputable section
namespace Tangential.CylSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylColumns CylStrip

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {v : Pt} {C D T : ℝ} {f k : Field}


def W (d : Built g c A I₀) (h ρ I δ : ℝ) :=
  E d h ρ I δ er * J d h ρ I δ et - J d h ρ I δ er * E d h ρ I δ et

lemma area_estimate (d : Built g c A I₀) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, CylPath.Path d h ρ I → ∀ δ t,
      (∫ s, W d h ρ I δ (s,t)) ≤ -(1/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := (PhaseSection.flat_area d 1).base
  filter_upwards [hb,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show 0 < 1/2/C by positivity))] with h hh hv ρ I z δ t
  have hp : orbit d h ρ I δ t ∈ PhasePath.zone I₀ := at_zone z.slope z.act _ _
  have he := hh _ hp
  simp only [PhaseBound.weight,zero_mul,exp_zero,one_mul,pow_one,Pi.add_apply,Pi.one_apply] at he
  simp only [W,Pi.sub_apply,Pi.mul_apply,wronskian]
  change PhaseSection.form d h (orbit d h ρ I δ t) ≤ _
  linarith [(abs_le.mp he).2,(le_div_iff₀' hC).mp hv]

lemma integrate_slice (ht : 0 < T) (hf : IntegrableOn f (region (some T)))
    (hb : ∀ t, (∫ s, f (s,t)) ≤ a) : (∫ x in region (some T), f x) ≤ T*a := by
  unfold IntegrableOn at hf
  rw [measure_region] at hf ⊢
  rw [integral_prod_symm _ hf]
  have hi : IntegrableOn (fun _ : ℝ => a) (spanZ (some T)) :=
    integrableOn_const (by simp [spanZ])
  refine (integral_mono hf.integral_prod_right hi hb).trans ?_
  simp [spanZ,Measure.real,Real.volume_Ioo,ht.le]

lemma W_int (z : CylPath.Path d h ρ I) (b : Bounds d h ρ I C) (δ T : ℝ) :
    IntegrableOn (W d h ρ I δ) (region (some T)) := by
  have hr := b.fields δ er (.inl rfl)
  have ht := b.fields δ et (.inr rfl)
  exact (((hr.1.right ht.2.1.sup).sub (hr.2.1.right ht.1.sup))).integrable
    ((((E_reg z δ er).mul (J_reg z δ et)).sub ((J_reg z δ er).mul (E_reg z δ et))).continuous) T

lemma form_y (ht : 0 < T) (hf : Smooth T f)
    (h1 : Bound C f) (h2 : Bound D (dy f)) : FormPartial (some T) (0,1) f (dy f) :=
  ⟨partial_y_classical (hf.reg.of_le (by simp)),⟨ht,hf.per⟩,⟨ht,hf.second.per⟩,
    h1.l2 hf.reg.continuous T,h2.l2 hf.second.reg.continuous T⟩

lemma by_parts (hf : FormPartial (some T) (0,1) f (dy f))
    (hk : FormPartial (some T) (0,1) k (dy k)) :
    pair (some T) (dy f) k + pair (some T) f (dy k) = 0 := by
  have hy := (hf.mul hk).y_zero
  rw [integral_add' (hf.derL2.integrable_mul hk.valL2) (hf.valL2.integrable_mul hk.derL2)] at hy
  exact hy

end Tangential.CylSize
