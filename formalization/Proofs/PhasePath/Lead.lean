module
public import Proofs.PhasePath.Scale

/-! The leading profile in frozen coordinates, globally periodic and regular down to the center. -/
@[expose] public noncomputable section
namespace Tangential.PhasePath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay PhaseDisk PhaseGraph Galerkin

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {I I₀ ρ y s α a : ℝ}
  {Z : Pt} {p : Point} {x : WPoint} {q : KPoint} {u v : Point → Line} {K : Speed}

variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)
  (hi : I₀ < g.Imax c)

def lead (g : Geometry) : Data := fun p s =>
  amp g (p.1,p.2.1) * profile b (localZ g p) (scale g (p.1,p.2.1)*s)

include hg in
lemma lead_period (p : Point) : lead b g (translated g p) = lead b g p := by
  funext s
  simp only [lead,translated,localZ,amp,scale,slope,slope_period hg]

include h hg in
theorem lead_regular : Regular g c (lead b g) := by
  have hd (p : Point) (hp : p ∈ band g c) :
      ContDiffAt ℝ ∞ (fun x : Point => amp g (x.1,x.2.1)) p :=
    (amp_smooth hg (z:=(p.1,p.2.1)) hp.1).comp p
      (f:=fun x : Point => (x.1,x.2.1)) (by fun_prop)
  have hh := ((change hg c).family (disk_family b h)).scale hd
  exact ⟨hh.congr (fun _ _ => rfl),lead_period b hg⟩

lemma polar_scale {κ : ℝ} (hk : 0 < κ) (hi : 0 ≤ I) (α : ℝ) :
    (twoThirds κ)⁻¹ • polar I α = polar (I / fourThirds κ) α := by
  rw [polar,polar,smul_smul,← mul_div_assoc,sqrt_div (by positivity),
    ← twoThirds_sq hk,sqrt_sq (twoThirds_pos hk).le,div_eq_inv_mul]

include h hg in
lemma lead_value (hr : ρ ∈ Icc (0:ℝ) 1) (y s α : ℝ) (hi : I ∈ Ico 0 (g.Imax c)) :
    write (lead b g) (ρ,y,s,polar I α) = g.Wpath c ρ y s α I := by
  rw [value,lead]
  simp only [localZ,amp,slope,polar_scale (hg.slope_pos hr y) hi.1,
    profile_polar b h (hg.path_action h hr y hi)]
  rfl

include h hg hi in
theorem lead_expansion :
    (∀ ρ ∈ Icc (0 : ℝ) 1, ∀ y s α : ℝ, ∀ I ∈ Icc 0 I₀,
      write (lead b g) (ρ,y,s,polar I α) = g.Wpath c ρ y s α I) ∧
    (∀ x ∈ wRange I₀, ContDiffAt ℝ ∞ (write (lead b g)) x) ∧
    (∀ a : ℝ, 0 < a → ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x ∈ wRange I₀,
      exp (a*|x.2.2.1|) * ‖iteratedFDeriv ℝ m (write (lead b g)) x‖ ≤ B) :=
  ⟨fun _ hr y s α _ hj => lead_value b h hg hr y s α ⟨hj.1,hj.2.trans_lt hi⟩,
    fun _ hx => (lead_regular b h hg).smooth h hg hi hx,
    fun _ ha => (lead_regular b h hg).bound h hg hi ha⟩

end Tangential.PhasePath
