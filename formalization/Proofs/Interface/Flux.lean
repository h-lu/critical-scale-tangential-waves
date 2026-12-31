module
public import Proofs.Interface.Origin

/-! Under the scaling of the normal coordinate the mass acquires
the inverse Jacobian. The angular speed cancels that factor. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology
variable {f : Field} {r T κ j : ℝ} {g : Geometry} {c : Cells}
variable {F : ℝ → Field} {P : Line}

lemma normal_mass (hf : Continuous f) (hr : 0 < r) (T : ℝ) :
    sqMass (slab T) (fun p => f (r*p.1,p.2)) = r⁻¹ * sqMass (slab T) f := by
  let σ : Pt → Pt := Prod.map (fun x => r*x) id
  have hsm : Measurable (fun x => r*x) := measurable_const.mul measurable_id
  have hs : Measurable σ := hsm.prodMap measurable_id
  have me : Measure.map σ (volume.restrict (region (some T))) =
      ENNReal.ofReal r⁻¹ • volume.restrict (region (some T)) := by
    have hm := Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
    simp only [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hr),smul_eq_mul] at hm
    rw [measure_region,show σ = Prod.map (fun x => r*x) (id : ℝ → ℝ) from rfl,
      ← Measure.map_prod_map _ _ hsm measurable_id,Measure.map_id,hm,Measure.prod_smul_left]
  have he := integral_map (μ:=volume.restrict (region (some T))) hs.aemeasurable
    (hf.pow 2).aestronglyMeasurable
  rw [me,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at he
  exact he.symm

lemma ActionData.kinetic_scaled (h : ActionData c F P) (hk : 0 < κ)
    (hj : j ∈ Ico 0 c.jMax) :
    let W : Field := fun p => twoThirds κ * c.F j (third κ * p.1,p.2)
    third κ * c.k j * sqMass (slab tau) (dy W) / tau = j*fourThirds κ := by
  have ht := third_pos hk
  have hd : Continuous (dy (c.F j)) := by
    rcases hj.1.eq_or_lt with he|hp
    · subst j; simp [Cells.F]; exact continuous_const
    exact (h.profile ⟨hp,hj.2⟩).1.second.smooth.continuous
  let v : Field := fun p => c.F j (third κ * p.1,p.2)
  have he : sqMass (slab tau) (dy (twoThirds κ • v)) =
      fourThirds κ * (third κ)⁻¹ * sqMass (slab tau) (dy (c.F j)) := by
    rw [dy_smul]
    simp only [sqMass,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul,twoThirds_sq hk]
    rw [mul_assoc]
    exact congrArg (fourThirds κ * ·) (normal_mass hd ht tau)
  change third κ * c.k j * sqMass (slab tau) (dy (twoThirds κ • v)) / tau = _
  rw [he]
  conv_rhs => rw [← h.kinetic hj]
  field_simp

lemma Geometry.Admissible.flux {ρ I : ℝ} (h : g.Admissible) (hc : ActionData c F P)
    (hr : ρ ∈ Icc (0:ℝ) 1) (y : ℝ) (hi : I ∈ Ico 0 (g.Imax c)) :
    let W := fun x : Pt => g.Wpath c ρ y x.1 x.2 I
    g.Kpath c (ρ,y,I) * sqMass (slab tau) (dy W) / tau = I :=
  (hc.kinetic_scaled (h.slope_pos hr y) (h.path_action hc hr y hi)).trans
    (div_mul_cancel₀ _ (fourThirds_pos (h.slope_pos hr y)).ne')

end Tangential
