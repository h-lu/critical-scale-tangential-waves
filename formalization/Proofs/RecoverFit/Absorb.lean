module
public import Proofs.RecoverFit.Difference

/-! Absorbing the mass of the nonlinear coefficient and proving both equalities exactly. -/
@[expose] public noncomputable section
namespace Tangential.RecoverFit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CylPath WaveTrial WaveParam Wall WaveOps WaveEquation RecoverOrbit 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {B C D K L M R e ε η I₁ I₂ α β μ q m : ℝ} {f u v F G : Field}
  {U V W X Y Z₁ : H g.Ω} {w : Coord g.Ω} {i j : ℕ} {b₀ : Waves}

def exponent (P : ℝ) := WaveOps.power P * 4 + 1

lemma exponent_pos (hP : 0 < P) : 0 < exponent P := by
  have hp := WaveOps.power_pos hP
  unfold exponent
  positivity

lemma cost (B P : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), B * (16*(WaveOps.size P h)^4) * (2*h^(exponent P)) < 1 := by
  have ht : Tendsto (fun h : ℝ => 32*B*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul (32*B))
  filter_upwards [ht.eventually (gt_mem_nhds one_pos),self_mem_nhdsWithin] with h he hh
  have h₁ := mem_Ioi.mp hh
  refine lt_of_eq_of_lt ?_ he
  rw [exponent,Real.rpow_add_one h₁.ne',Real.rpow_mul h₁.le,
    show (4:ℝ) = (↑(4:ℕ) : ℝ) from by norm_num,Real.rpow_natCast,WaveOps.size]
  have hh' := Real.rpow_pos_of_pos h₁ (WaveOps.power P)
  field_simp
  ring

lemma small_correction (d : Built g c A I₀) (hP : 0 < P) :
    AllOrders fun e h => ∀ I n, Circuit d h 1 I n → h^P ≤ I →
      ∀ δ, ‖massOf g.Ω (answer d h I δ)‖ ≤ e := by
  have he := mass_jets d hP 0
  simp only [iteratedDeriv_zero] at he
  exact of_flat he (fun {_ _ _} hab H I n z hi δ => (H I n z hi δ).trans hab)

theorem absorb (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I →
      ∀ f, g.DeficitSolution A h f → (∃ α, g.Size (f-trial d h I α) (h*h^(exponent P))) →
      ∃ δ, g.equal f (corrected d h I δ) ∧ (waves d).Critical g A h n I δ := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  let L := ‖readC (Wall.domain d.geo)‖
  have hm := exponent_pos hP
  filter_upwards [cost L P,WaveOps.uniform d hP,WaveEquation.data d hP,
    small_correction d hP _ hm,orthogonal d hP _ hm] with h ht hs hz hb ho I n hc hi f hf he
  have z := hz I n hc hi
  have hu := hf.2.1.1.continuousOn
  obtain ⟨δ,hδ,ha⟩ := ho I n hc hi f hu he
  have hv := classical_of_smooth (z.corrected_reg δ)
  have h₁ := mass_bound z hu ha (hb I n hc hi δ)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ L * (16*(WaveOps.size P h)^4) by
    unfold L; positivity)
  obtain ⟨hen,hb'⟩ := unique z (classical_sub hf.2.1 hv)
    ((Wall.domain d.geo).neumann_sub hf.2.1 hv hf.2.2.1 (z.neumann δ))
    (multiplier_cont z δ hu) (equation z hf δ) (phase_condition z hu hδ) (hs I n hc hi δ)
    (h₂.trans_lt ht)
  refine ⟨δ,fun x hx => sub_eq_zero.mp (hen hx),?_⟩
  rw [Waves.Critical,WaveEnergy.identity z,z.multiplier,WaveEquation.scalar,
    neg_eq_zero.mp hb',zero_mul,zero_mul]

end Tangential.RecoverFit
