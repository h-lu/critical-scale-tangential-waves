module
public import Proofs.Data.Weight

/-! The trace gap eliminates a zero-axis solution of the averaged
linearized equation at sufficiently small tangential growth. -/
@[expose] public noncomputable section
namespace Tangential.Data
open Set MeasureTheory Filter Rates
open scoped ContDiff
variable {U V D : Field} {p : Line} {d ν a : ℝ}

lemma energy_bound (hp : Weight none p d) (hD : ContDiff ℝ 2 D)
    (hl : ∀ x, lap D x = (U x+V x)*D x) (x : Pt) :
    let v := jet (transverse p * D)
    density U v x + density V v x ≤
    2*(dx (fluxX p D) x + dy (fluxY p D) x) + 2*d^2*v.1 x^2 := by
  have hd := hD.differentiable (by decide)
  have hs : |dy (transverse p) x| ≤ d*transverse p x := hp.slope _
  have hh := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,mul_pow] at hh
  dsimp only [jet,density]
  rw [flux_eq hp hD,hl,dx_mul hp.diff hd,dy_mul hp.diff hd,dx_transverse]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.zero_apply]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (D x))]

def GapAt (a : ℝ) := ∀ U, Matched U → ∀ v, CellForm none v → ZeroNormalTrace v →
  a*cellMass none v ≤ cellQ none U v

lemma trace_zero (hgap : GapAt a) (hd : 0 < d) (ha : d^2 < a) (hν : ν < d)
    (hU : Matched U) (hV : Matched V) (hD : Higher (Tilted ν) 2 (fun _ : Unit => D))
    (hz : ∀ z, D (0,z) = 0) (hl : ∀ x, lap D x = (U x+V x)*D x) : D = 0 := by
  let p := shade d
  let v := jet (transverse p*D)
  have hp : Weight none p d := shade_weight hd
  have h2 : ContDiff ℝ 2 D := c2 (hD.base.1 ())
  have hc : ContDiff ℝ 1 (transverse p*D) := hp.reg.mul (h2.of_le (by decide))
  have h0 := first (D := D) hd hν hD.1
  have hx : FirstLocalized none (fluxX p D) := h0.mul (first (D := dx D) hd hν hD.2.1)
  have hy : FirstLocalized none (fluxY p D) := h0.mul (first (D := dy D) hd hν hD.2.2)
  have hv : CellForm none v := jet_form hc trivial h0.confined
  have ht : ZeroNormalTrace v := Trace.classical_zero hc (fun z => by simp [hz])
  have hu := hv.int_density hU
  have hw := hv.int_density hV
  have hi : IntegrableOn (fun x => 2*d^2*v.1 x^2) (region none) := hv.int_mass.const_mul _
  have hj : IntegrableOn (fun x => 2*(dx (fluxX p D) x + dy (fluxY p D) x)) (region none) :=
    (hx.2.2.1.integrable.add hy.2.2.2.integrable).const_mul _
  have he : cellQ none U v + cellQ none V v ≤ 2*d^2*cellMass none v := by
    rw [q_eq,q_eq,← integral_add hu hw,cellMass,sqMass,← integral_const_mul]
    have h1 : (∫ x in region none, density U v x + density V v x) ≤
        ∫ x in region none, 2*(dx (fluxX p D) x + dy (fluxY p D) x)+2*d^2*v.1 x^2 :=
      integral_mono (hu.add hw) (hj.add hi) (fun x => energy_bound hp h2 hl x)
    rw [integral_add hj hi,hx.div_zero hy trivial,zero_add] at h1
    exact h1
  have hm : cellMass none v = 0 := by
    refine le_antisymm ?_ (integral_nonneg (fun x => sq_nonneg _))
    by_contra! hh
    linarith only [he,hgap U hU v hv ht,hgap V hV v hv ht,mul_lt_mul_of_pos_right ha hh]
  have hsq : (fun x => v.1 x^2) =ᵐ[volume.restrict (region none)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hv.int_mass).mp hm
  rw [region,Measure.restrict_univ] at hsq
  have hall := (Continuous.ae_eq_iff_eq volume (hc.continuous.pow 2) continuous_zero).mp hsq
  ext x
  have he' : (p x.2*D x)^2 = 0 := congrFun hall x
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp he')).resolve_left (hp.pos _).ne'

end Tangential.Data
