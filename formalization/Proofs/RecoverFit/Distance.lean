module
public import Proofs.RecoverPhysical.Distance

/-! Squared distance to the compact trial circle in the physical mass space. -/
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

def embed (d : Built g c A I₀) (f : Field) := includeC (Wall.domain d.geo) (pack g f)

lemma embed_ae (d : Built g c A I₀) (hf : ContinuousOn f g.closed) :
    ⇑(embed d f) =ᵐ[Wall.μ g.Ω] f := by
  rw [embed,pack_eq hf]
  exact (Wall.domain d.geo).ae_restrict _

lemma embed_sub (d : Built g c A I₀) (hf : ContinuousOn f g.closed) (hu : ContinuousOn u g.closed) :
    embed d (f-u) = embed d f - embed d u :=
  Lp.ext ((embed_ae d (hf.sub hu)).trans ((Lp.coeFn_sub ..).trans
    ((embed_ae d hf).sub (embed_ae d hu))).symm)

lemma unit_bound (d : Built g c A I₀) :
    ∃ K > 0, ∀ f, ContinuousOn f g.closed → ∀ e ≥ 0, g.Size f e → ‖embed d f‖ ≤ K*e := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  let L := includeC (Wall.domain d.geo)
  refine ⟨‖L‖+1,by positivity,fun f hf e he hu => (L.le_opNorm _).trans ?_⟩
  refine mul_le_mul (lt_add_one _).le ((ContinuousMap.norm_le _ he).mpr ?_)
    (norm_nonneg _) (by positivity)
  intro x
  rw [pack_at hf,Real.norm_eq_abs]
  exact hu x x.2

def error (d : Built g c A I₀) (h I : ℝ) (U : H g.Ω) (δ : ℝ) :=
  U - embed d (trial d h I δ)
def objective (d : Built g c A I₀) (h I : ℝ) (U : H g.Ω) (δ : ℝ) :=
  ⟪error d h I U δ,error d h I U δ⟫

lemma velocity (z : Circuit d h 1 I n) (U : H g.Ω) (δ : ℝ) :
    HasDerivAt (error d h I U) (-(√(2*I) • direction d h I δ)) δ := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  have ht := packed_deriv (g:=g) (Y:=trial d h I) (WaveTrial.smooth z) δ
  have he := (includeC (Wall.domain d.geo)).hasFDerivAt.comp_hasDerivAt δ ht
  have hv : embed d (phaseDeriv (trial d h I) δ) = √(2*I) • direction d h I δ := by
    apply Lp.ext
    apply (embed_ae _ ((show WaveResidual.Joint (trial d h I) from WaveTrial.smooth z).next.at_phase δ).continuous.continuousOn).trans
    apply EventuallyEq.symm
    apply (Lp.coeFn_smul ..).trans
    filter_upwards [direction_ae z δ] with x hx
    rw [Pi.smul_apply,smul_eq_mul,hx]
    exact (phase_derivative z δ x).deriv.symm
  rw [← hv]
  exact he.const_sub U

lemma gradient (z : Circuit d h 1 I n) (U : H g.Ω) (δ : ℝ) :
    HasDerivAt (objective d h I U)
      (-(2*√(2*I))*⟪direction d h I δ,error d h I U δ⟫) δ := by
  have ht := velocity z U δ
  convert ht.inner ℝ ht using 1
  · rfl
  rw [inner_neg_left,inner_neg_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (error d h I U δ) (direction d h I δ)]
  ring

end Tangential.RecoverFit
