module
public import Proofs.WaveQuasi.Mass

/-! The unshifted Neumann equation on the energy space and its classical realization. -/
@[expose] public noncomputable section
namespace Tangential.WaveQuasi
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial CylColumns CylSize WaveResidual

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

open scoped RealInnerProductSpace

open Wall LevelInverse

variable {U : Wall.System g h u} {X Y : graph g.Ω} {R₁ R₂ : H g.Ω} {J₁ J₂ : Jet}


def form (U : Wall.System g h u) := shifted U 0

def Law (U : Wall.System g h u) (X : graph g.Ω) (R : H g.Ω) :=
  ∀ Y, form U X Y = ⟪R,J g.Ω Y⟫

lemma diagonal (U : Wall.System g h u) (hx : Rep X J₁) :
    form U X X = g.Q h u J₁ := by
  rw [form,LevelInverse.diagonal U 0 hx,zero_mul,add_zero]

lemma symmetric (U : Wall.System g h u) (X Y : graph g.Ω) :
    form U X Y = form U Y X := LevelInverse.symmetric U 0 X Y

lemma expanded (U : Wall.System g h u) (X Y : graph g.Ω) :
    form U X Y = h^2*(⟪Wall.X g.Ω X,Wall.X g.Ω Y⟫ + ⟪Wall.Y g.Ω X,Wall.Y g.Ω Y⟫) +
      ⟪Wall.mult U.w (J g.Ω X),J g.Ω Y⟫ := by
  rw [form,LevelInverse.apply,U.components]
  ring

lemma law_iff (U : Wall.System g h u) :
    Law U X R₁ ↔ Poisson X ((h^2)⁻¹ • (R₁ - Wall.mult U.w (J g.Ω X))) := by
  unfold Law Poisson
  apply forall_congr'
  intro Y
  rw [expanded,real_inner_smul_left,inner_sub_left,← div_eq_inv_mul,
    eq_div_iff (sq_pos_of_pos U.positive).ne']
  constructor <;> intro he <;> linarith only [he]

lemma classical (U : Wall.System g h u) (hx : Rep X (jet f))
    (hf : Classical g.Ω f) (hn : Neumann g.Ω f)
    (hr : ⇑R₁ =ᵐ[Wall.μ g.Ω] F) (hc : ContinuousOn F g.closed)
    (he : ∀ p ∈ g.Ω, g.P h u f p = F p) : Law U X R₁ := by
  let r := fun p => (F p - g.potential h u p*f p)/h^2
  have hh : h^2 ≠ 0 := (sq_pos_of_pos U.positive).ne'
  have hm : ⇑((h^2)⁻¹ • (R₁ - Wall.mult U.w (J g.Ω X))) =ᵐ[Wall.μ g.Ω] r := by
    apply (Lp.coeFn_smul ..).trans
    have ht := (Lp.coeFn_sub ..).trans (hr.sub (U.coeff hx.val))
    filter_upwards [ht] with p hp
    dsimp only [r]
    rw [Pi.smul_apply,smul_eq_mul,hp,div_eq_inv_mul]
    rfl
  apply (law_iff U).mpr
  apply (poisson_iff hx hm).mpr
  have hs : ContinuousOn r g.closed :=
    (hc.sub (U.smooth.continuousOn.mul hf.1.continuousOn)).div_const _
  apply (U.dom.classical_weak hf hn hs ?_).2
  intro p hp
  dsimp only [r]
  rw [eq_div_iff hh,← he _ hp,Geometry.P]
  ring

lemma compact_law (U : Wall.System g h u) (hf : testOn g.Ω f) (hg : g.Admissible)
    (hr : ⇑R₁ =ᵐ[Wall.μ g.Ω] g.P h u f) (hc : ContinuousOn (g.P h u f) g.closed) :
    ∃ X, Rep X (jet f) ∧ Law U X R₁ := by
  obtain ⟨X,hx⟩ := Wall.encode (test_form hg.isOpen ⟨_,hf⟩)
  exact ⟨X,hx,classical U hx (classical_of_smooth hf.1.contDiffOn)
    (PhaseReference.neumann hg.isOpen hf) hr hc (fun _ _ => rfl)⟩

end Tangential.WaveQuasi
