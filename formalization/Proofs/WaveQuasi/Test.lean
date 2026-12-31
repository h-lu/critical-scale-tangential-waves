module
public import Proofs.WaveQuasi.Law

/-! A quasimode test on the entire weak Neumann domain with its true mass pairing. -/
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


def pairing (g : Geometry) (f : Field) (v : Jet) := ∫ x in g.Ω, v.1 x * f x

lemma pair (hx : Rep X J₁) (hy : Rep Y (jet f)) :
    pairing g f J₁ = ⟪J g.Ω X,J g.Ω Y⟫ := (inner_eq hx.val hy.val).symm

lemma mass_eq (hx : Rep X J₁) : g.mass J₁ = ‖J g.Ω X‖^2 := hx.mass.symm

lemma nonzero (U : Wall.System g h u) (hv : HOne g.Ω J₁) (hq : g.Q h u J₁ < 0) :
    0 < g.mass J₁ := by
  obtain ⟨X,hx⟩ := encode hv
  rw [mass_eq hx]
  obtain ⟨a,ha,h⟩ := U.coercive
  have he : 0 ≤ U.B X X :=
    (mul_nonneg (mul_nonneg ha.le (norm_nonneg _)) (norm_nonneg _)).trans (h _)
  rw [U.diagonal hx,mass_eq hx] at he
  exact (sq_nonneg _).lt_of_ne fun hz => by rw [← hz,mul_zero,add_zero] at he; exact hq.not_ge he

lemma expansion (hy : Rep Y J₁) (hx : Rep X J₂) (hr : Law U X R₁) (t : ℝ) :
    g.Q h u (J₁ + t • J₂) =
      g.Q h u J₁ + (2*t*⟪J g.Ω Y,R₁⟫ + t^2*⟪J g.Ω X,R₁⟫) := by
  rw [← diagonal U (hy.add (hx.smul t)),← diagonal U hy]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul]
  rw [symmetric U Y X,hr Y,hr X,real_inner_comm R₁ (J g.Ω Y),real_inner_comm R₁ (J g.Ω X)]
  ring

lemma test (hx : Rep X (jet f)) (hr : Law U X R₁)
    (he : 0 ≤ e) (hp : 0 < g.mass (jet f)) (hs : ‖R₁‖^2 ≤ e^2 * g.mass (jet f)) :
    GapForm.Test (HOne g.Ω) g.mass (g.Q h u) (pairing g f) (jet f) e := by
  refine ⟨he,hp,⟨?_,?_⟩,fun v _ => integral_nonneg (fun _ => sq_nonneg _),
    fun _ => nonzero U,fun v hv t => form_add hv (form_smul hx.form t),?_,?_,?_,?_⟩
  · simpa using form_smul hx.form 0
  · simp [Geometry.mass,sqMass,Geometry.Q,Tangential.form,pairing]
  · intro j b hb z
    choose Y hy using fun i => encode (hb i)
    have hh : Rep (∑ i, z i • Y i) (∑ i, z i • b i) :=
      Rep.sum _ fun i _ => (hy i).smul _
    rw [pair hh hx,map_sum,sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,real_inner_smul_left,pair (hy i) hx]
  · intro v hv t
    obtain ⟨Y,hy⟩ := encode hv
    rw [pair (hy.add (hx.smul t)) hx,pair hy hx,mass_eq hx,map_add,map_smul,inner_add_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
  · intro v hv t
    obtain ⟨Y,hy⟩ := encode hv
    rw [mass_eq (hy.add (hx.smul t)),mass_eq hy,mass_eq hx,pair hy hx,map_add,map_smul,
      GapForm.mass_expansion]
  intro v hv t
  obtain ⟨Y,hy⟩ := encode hv
  rw [expansion hy hx hr,mass_eq hy,mass_eq hx]
  rw [mass_eq hx] at hs
  exact add_le_add_right (GapForm.estimate he hs (J g.Ω Y) t) _

end Tangential.WaveQuasi
