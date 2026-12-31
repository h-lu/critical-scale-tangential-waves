module
public import Proofs.CylColumns.Drift

/-! The two first order equations, with the residual differentiated in Cartesian directions. -/
@[expose] public noncomputable section
namespace Tangential.CylColumns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open PhaseDecay hiding wave
open PhasePath PhaseOrbit PhaseGraph PhaseFlux PhaseInterior PhaseUpper PhaseSection

variable {p q : Point} {u : Data} {v : Pt} {α : ℝ}


def E (d : Built g c A I₀) (h ρ I δ : ℝ) := carried d h ρ I δ (pos d h)
def J (d : Built g c A I₀) (h ρ I δ : ℝ) := carried d h ρ I δ (mom d h)
def error (d : Built g c A I₀) (h ρ I δ : ℝ) (v : Pt) (x : Pt) :=
  fderiv ℝ (PhaseDefect.physical d h) (d.approx.longPoint h ρ I δ x)
    (PhaseSection.insert (arm v (phase d h ρ I δ x.2)))

lemma normal_d (z : CylPath.Path d h ρ I) (hu : Family (PhaseInterior.patch g c) u)
    (v : Pt) (δ : ℝ) :
    dx (carried d h ρ I δ u v) = carried d h ρ I δ (dn u) v := by
  funext x
  exact (hu.normal.next hu.param hu.d.param (arm v (phase d h ρ I δ x.2)) _ (in_patch z δ x.2) x.1).deriv

lemma parallel (z : CylPath.Path d h ρ I) (δ : ℝ) (v : Pt) :
    carried d h ρ I δ (PhaseSection.normal d h) v = met d h ρ * dx (E d h ρ I δ v) := by
  rw [E,normal_d (u:=pos d h) z (profile d z.valid)]
  funext x
  exact normal_parallel d z.valid _ (in_patch z δ x.2) (arm v (phase d h ρ I δ x.2)) rfl rfl x.1

lemma value_d (z : CylPath.Path d h ρ I) (δ : ℝ) (v : Pt) (x : Pt) :
    dy (E d h ρ I δ v) x =
      met d h ρ x * J d h ρ I δ v x - twist d h ρ I x.2 * v.1 * E d h ρ I δ et x := by
  have hz : Family (PhaseInterior.patch g c) (pos d h) := profile d z.valid
  have he := PhaseSection.parallel (hz.field (regular_speed d z.valid)) (momentum d z.valid)
    (fixed_metric d h) (velocity d z.valid)
  rw [dy,E,(derivative z hz v δ x.1 x.2).deriv]
  exact congrArg (· - _) (he _ (in_patch z δ x.2) (arm v (phase d h ρ I δ x.2)) rfl rfl x.1)

def Regular (d : Built g c A I₀) (h : ℝ) :=
  ∀ x ∈ wRange I₀, DifferentiableAt ℝ (PhaseDefect.physical d h) x

lemma regular (d : Built g c A I₀) : ∀ᶠ h in 𝓝[>] (0:ℝ), Regular d h := by
  filter_upwards [(PhaseDefect.force d 0).reg] with h hh x hx
  exact (hh _ hx).differentiableAt (by simp)

lemma carried_add {f k : Data} (hf : Family (PhaseInterior.patch g c) f)
    (hk : Family (PhaseInterior.patch g c) k) (z : CylPath.Path d h ρ I) (δ : ℝ) (v : Pt) :
    carried d h ρ I δ (f+k) v = carried d h ρ I δ f v + carried d h ρ I δ k v := by
  funext x
  have hp := in_patch z δ x.2
  exact DFunLike.congr_fun ((hf.param.base.diff hp x.1).hasFDerivAt.add
    (hk.param.base.diff hp x.1).hasFDerivAt).fderiv _

lemma momentum_d (z : CylPath.Path d h ρ I) (hd : Regular d h) (δ : ℝ) (v : Pt) (x : Pt) :
    dy (J d h ρ I δ v) x = met d h ρ x * pot d h ρ I δ x * E d h ρ I δ v x -
      dx (met d h ρ * dx (E d h ρ I δ v)) x - error d h ρ I δ v x -
        twist d h ρ I x.2 * v.1 * J d h ρ I δ et x := by
  have hm : Family (PhaseInterior.patch g c) (mom d h) := momentum d z.valid
  have hn := normal_family d z.valid
  have hp := in_patch z δ x.2
  have hx : carried d h ρ I δ (accel d h) v x =
      PhaseSection.multiplier d h (orbit d h ρ I δ x.2) x.1 * E d h ρ I δ v x - error d h ρ I δ v x :=
    accel_d d z.valid hp (q:=arm v (phase d h ρ I δ x.2)) rfl rfl (hd _ (z.point δ x))
  have he : PhaseSection.multiplier d h (orbit d h ρ I δ x.2) x.1 = met d h ρ x * pot d h ρ I δ x := by
    rw [pot_eq,mul_sub 2]
    rfl
  rw [accel,carried_add (hm.field (regular_speed d z.valid)) hn.d z,Pi.add_apply,
    ← normal_d z hn,parallel z,he,← eq_sub_iff_add_eq] at hx
  rw [J,dy,(derivative z hm v δ x.1 x.2).deriv]
  change carried d h ρ I δ _ v x - _ = _
  rw [hx,sub_right_comm _ (error d h ρ I δ v x)]


end Tangential.CylColumns
