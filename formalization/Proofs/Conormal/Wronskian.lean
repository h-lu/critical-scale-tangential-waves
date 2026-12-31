module
public import Proofs.Conormal.Response

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Galerkin Ends
variable {c : Cells} {W f : Field} {l a : ℝ}

def flux (f g : Field) (a : ℝ) := dy f*g - f*dy g + a • (g*g)
def transverse (f g : Field) := f*dx g - dx f*g

namespace Change
variable (h : Change c W (2*l) f a)
include h
lemma flux_core : Core (2*l) (flux f (dy W) a) := by
  have hk := h.base.smooth
  exact ((h.core.second.mul hk).sub (h.core.mul hk.second)).add ((hk.mul hk).smul a)

lemma transverse_core : Core (2*l) (transverse f (dy W)) :=
  (h.core.mul h.base.smooth.first).sub (h.core.first.mul h.base.smooth)

lemma flux_eq : dy (flux f (dy W) a) = dx (transverse f (dy W)) := by
  have k := h.base.smooth
  have i := h.core
  rw [flux,transverse,dy_add ((i.second.mul k).sub (i.mul k.second)).diff
    ((k.mul k).smul a).diff,dy_sub (i.second.mul k).diff (i.mul k.second).diff,
    dy_mul i.second.diff k.diff,dy_mul i.diff k.second.diff,dy_smul,dy_mul k.diff k.diff,
    dx_sub (i.mul k.first).diff (i.first.mul k).diff,dx_mul i.diff k.first.diff,
    dx_mul i.first.diff k.diff]
  ext p
  have h1 := h.lap_f p
  have h2 : lap (dy W) p = 2*c.U W p*dy W p := h.base.wave.1.lap_dy_eq h.base.lines.isUpper p
  simp only [lap,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul] at h1 h2 ⊢
  linear_combination dy W p * h1 - f p * h2

lemma flux_section (z : ℝ) :
    sectionInt (flux f (dy W) a) z = ∫ s, crestK W s * f (s,0) := by
  have hd (y : ℝ) : HasDerivAt (sectionInt (flux f (dy W) a)) 0 y := by
    have hf := h.flux_core
    have ht := h.transverse_core
    have hh := hf.decay.integral_dy hf.second.decay hf.diff y
    rwa [h.flux_eq,ht.decay.integral_dx ht.first.decay ht.diff y] at hh
  rw [is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) z 0]
  unfold sectionInt
  apply integral_congr_ae
  filter_upwards with s
  simp only [flux,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,crestK,h.base.crest]
  ring

lemma total : (∫ p in region (some (2*l)), flux f (dy W) a p) =
    2*Tangential.pair (some (2*l)) (dy f) (dy W) +
      a*Tangential.pair (some (2*l)) (dy W) (dy W) := by
  have hk := h.base.smooth
  have hi := h.core.second.l2.integrable_mul hk.l2
  have hj := h.core.l2.integrable_mul hk.second.l2
  have hh : Integrable (a • (dy W*dy W)) (volume.restrict (region (some (2*l)))) :=
    ((hk.mul hk).smul a).localized.integrable
  have hK := k_pair h.base.wave.2.1 h.core (h.base.wave.1.core h.base.lines.isUpper h.base.wave.2.2.1)
  simp only [Tangential.pair,K,Pi.neg_apply,mul_neg,integral_neg] at hK
  rw [flux,integral_add' (hi.sub hj) hh,integral_sub' hi hj]
  simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Tangential.pair,integral_const_mul]
  linarith only [hK]

lemma crest : (∫ s, crestK W s * f (s,0)) ≠ 0 := by
  intro he
  apply h.pair
  rw [← h.total]
  have hi := h.flux_core.localized.integrable
  unfold IntegrableOn at hi
  rw [measure_region] at hi ⊢
  rw [integral_prod_symm _ hi]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun z => (h.flux_section z).trans he)
end Change

end Tangential.Conormal
