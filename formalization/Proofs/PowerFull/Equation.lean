module
public import Proofs.PowerFull.Tests

/-! Normalization of the forward iterates and their exact divergence equation. -/
@[expose] public noncomputable section
namespace Tangential.PowerFull
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

open PowerForm ModeWeak
variable {W : Field}


def rawX (P : Wall.Layer.Patch g) (e : Focus g c) (n j : ℕ) : Field :=
  wave P e.ρ (e.H n) (e.L n) (e.Z n) (e.X n j)

def rawY (P : Wall.Layer.Patch g) (e : Focus g c) (n j : ℕ) : Field :=
  wave P e.ρ (e.H n) (e.L n) (e.Z n) (e.Y n j)

lemma smoothX (P : Wall.Layer.Patch g) (e : Focus g c) (n j : ℕ) :
    ContDiff ℝ ∞ (rawX P e n j) :=
  smooth_wave P ((e.data.chain n).smoothX j) _ _ _ _

lemma smoothY (P : Wall.Layer.Patch g) (e : Focus g c) (n j : ℕ) :
    ContDiff ℝ ∞ (rawY P e n j) :=
  smooth_wave P ((e.data.chain n).smoothY j) _ _ _ _

def X (P : Wall.Layer.Patch g) (e : Focus g c) (hq : Guard e.ρ T M q) (n j : ℕ) :=
  cut hq (smoothX P e n j)

lemma pot_shift (e : Focus g c) (n : ℕ) (p : Pt) :
    e.ρ^2 * ModeScale.potential g e.ρ (e.H n) (e.L n)
      (TubeWeak.pot g (e.H n) (e.U n) (-(e.C+1))) p =
      e.ρ^2 * localPot e n p + (e.C+1) := by
  simp only [ModeScale.potential,localPot,ModeAxis.potentials,ModeAxis.fields,Pi.smul_apply,
    smul_eq_mul,mul_inv_cancel_left₀ (sq_pos_of_pos e.pos).ne',read,
    Geometry.tubeField,TubeWeak.pot,Pi.zero_apply,sub_zero,sub_neg_eq_add]

lemma equation (P : Wall.Layer.Patch g) (e : Focus g c)
    (hp : p ∈ PowerWindow.region g e.ρ (e.H n) T) (j : ℕ) :
    e.ρ^2 * divergence (met e n) (rawX P e n j) p =
      e.ρ^2 * (met e n p * dx (met e n) p * dx (rawX P e n j) p +
        along e n p * dy (rawX P e n j) p) +
      met e n p ^ 2 * (e.ρ^2 * localPot e n p + (e.C+1)) * rawX P e n j p -
      met e n p ^ 2 * (e.C+1+e.E n) * rawX P e n (j+1) p := by
  have hs := region_cover (e.L n) hp
  have hx := zone_subset e.data.geo (maps e.data.geo hs)
  let L := TubeWeak.pot g (e.H n) (e.U n) (-(e.C+1))
  have ho : e.ρ^2 * operator g e.ρ (e.H n) (e.L n) L (rawX P e n j) p =
      met e n p ^ 2 * (e.C+1+e.E n) * rawX P e n (j+1) p := by
    unfold rawX L met
    rw [wave_equation P ((e.data.chain n).smoothX j) hs,(e.data.chain n).full j _ hx,
      wave_eq P hs,← mul_assoc,mul_div_cancel₀ _ (sq_pos_of_pos e.pos).ne']
    unfold Geometry.tubeField chart
    ring
  rw [show divergence (met e n) (rawX P e n j) p = _ from
    ModeWeak.identity e.data.geo (smoothX P e n j) L e.ρ (e.H n) (e.L n) p,
    ← pot_shift e n p]
  unfold met along L at *
  linear_combination -ho

end Tangential.PowerFull
