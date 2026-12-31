module
public import Proofs.CylSize.Columns

/-! Uniform bounds for both columns and their longitudinal derivatives. -/
@[expose] public noncomputable section
namespace Tangential.CylSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylColumns CylStrip

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {v : Pt} {C D T : ℝ} {f k : Field}


structure Bounds (d : Built g c A I₀) (h ρ I C : ℝ) : Prop where
  pos : 0 < C
  metric : ∀ x, met d h ρ x ∈ Icc (1/2:ℝ) 2
  close : CylForm.SmallMetric (met d h ρ) 1
  fields : ∀ δ v, v = er ∨ v = et →
    Bound C (E d h ρ I δ v) ∧ Bound C (J d h ρ I δ v) ∧
    Bound C (dy (E d h ρ I δ v)) ∧ Bound C (dy ((met d h ρ)⁻¹ * E d h ρ I δ v))

lemma inv_bound {M : Field} (hm : CylForm.SmallMetric M 1) (x : Pt) : |(M⁻¹) x| ≤ 2 := by
  rw [Pi.inv_apply,abs_of_pos (inv_pos.mpr (hm.1 x))]
  linarith [(abs_le.mp (hm.2.2.1 x)).2]

lemma mul_bound {M : Field} (hm : ∀ x, M x ∈ Icc (1/2:ℝ) 2) (x : Pt) : |M x| ≤ 2 :=
  abs_le.mpr ⟨by linarith [(hm x).1],(hm x).2⟩

lemma dy_est {L : ℝ} (z : CylPath.Path d h ρ I) (hm : ∀ x, met d h ρ x ∈ Icc (1/2:ℝ) 2)
    (hk : ∀ t, |twist d h ρ I t| ≤ L)
    (hv : v = er ∨ v = et) (hj : Bound C (J d h ρ I δ v)) (he : Bound C (E d h ρ I δ et)) :
    Bound (2*C+L*C) (dy (E d h ρ I δ v)) := by
  have hv' : |v.1| ≤ (1:ℝ) := by rcases hv with rfl|rfl <;> simp [er,et]
  have ht (x : Pt) : |twist d h ρ I x.2 * v.1| ≤ L := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv').trans (hk _)
  rw [show dy (E d h ρ I δ v) = _ from funext (value_d z δ v)]
  exact (hj.left (mul_bound hm)).sub (he.left ht)

lemma prod_est {M : Field} (hm : Smooth T M) (hk : CylForm.SmallMetric M 1)
    (hf : Differentiable ℝ f) (h1 : Bound C f) (h2 : Bound D (dy f)) :
    Bound (1*C+2*D) (dy (M⁻¹*f)) := by
  rw [dy_mul (CylForm.reciprocal hm (fun x => (hk.1 x).ne')).diff hf]
  exact (h1.left hk.2.2.2.2).add (h2.left (inv_bound hk))

lemma uniform (d : Built g c A I₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, CylPath.Path d h ρ I → Bounds d h ρ I C := by
  obtain ⟨a,K,ha,hK,hf⟩ := d.margins
  obtain ⟨C,hC,he⟩ := col_estimate d
  let L := 2*I₀*K
  have hI := d.range.1
  have hl : 0 ≤ L*C := by unfold L; positivity
  let D := 2*C+L*C
  have hd : 0 < D := by unfold D; positivity
  refine ⟨1*C+2*D,by positivity,?_⟩
  filter_upwards [hf,he,nice d,small_metric d one_pos] with h hk hb hm hi ρ I z
  have ht (t : ℝ) : |twist d h ρ I t| ≤ L := by
    have hh := (hk (ρ,h*t,I) ⟨z.slope,z.act⟩).2
    rw [twist,abs_mul,abs_of_nonneg (mul_nonneg two_pos.le z.act.1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left z.act.2 two_pos.le)
      (abs_le.mpr ⟨hh.1,hh.2.trans (by linarith)⟩) (abs_nonneg _) (by positivity)
  specialize hm ρ z.slope
  specialize hi ρ z.slope
  refine ⟨by positivity,hm,hi,?_⟩
  intro δ v hv
  obtain ⟨h1,h2⟩ := hb ρ I z δ v hv
  have h3 := dy_est z hm ht hv h2 (hb ρ I z δ et (.inr rfl)).1
  have h4 := prod_est (met_smooth d z.pos ρ) hi ((E_reg z δ v).differentiable (by simp)) h1 h3
  exact ⟨h1.mono (by linarith only [hd]),h2.mono (by linarith only [hd]),
    h3.mono (by change D ≤ _; linarith only [hC,hd]),h4⟩

end Tangential.CylSize
