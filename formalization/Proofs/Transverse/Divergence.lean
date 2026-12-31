module
public import Proofs.Transverse.Energy

/-! Plane divergence with only the current and the sum of its partial derivatives integrable. -/
@[expose] public noncomputable section
namespace Tangential.Transverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux

variable {X Y V f : Field} {p q : Line}

lemma divergence_test (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y)
    (hp : compactLine p) (hq : compactLine q) :
    (∫ x, (dx X + dy Y) x*tensor p q x) =
      -(∫ x, X x * tensor (deriv p) q x) - ∫ x, Y x * tensor p (deriv q) x := by
  have hw := jet_weak (hx.of_le (by simp))
  have hv := jet_weak (hy.of_le (by simp))
  have h1 := (hw.2.2.2 _ (tensor_test hp hq)).1
  have h2 := (hv.2.2.2 _ (tensor_test hp hq)).2
  simp only [jet,dx_tensor,dy_tensor,Measure.restrict_univ] at h1 h2
  simp only [Pi.add_apply,add_mul]
  erw [integral_add (tensor_integrable hw.2.1 hp hq) (tensor_integrable hv.2.2.1 hp hq)]
  exact (congrArg₂ (· + ·) h1 h2).trans (sub_eq_add_neg ..).symm

lemma divergence_zero (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y)
    (ix : Integrable X) (iy : Integrable Y) (id : Integrable (dx X + dy Y)) :
    (∫ x, (dx X + dy Y) x) = 0 := by
  have h1 := tensor_limit (t:=none) id.integrableOn cutoff_lim cutoff_lim
  have h2 := (tensor_limit (t:=none) ix.integrableOn cutoff_der_lim cutoff_lim).neg.sub
    (tensor_limit (t:=none) iy.integrableOn cutoff_lim cutoff_der_lim)
  simp only [region,Measure.restrict_univ,mul_zero,neg_zero,sub_zero,mul_one] at h1 h2
  exact tendsto_nhds_unique (h1.congr (fun n =>
    divergence_test hx hy (cutoff_compact n) (cutoff_compact n))) h2

def current (p : Line) (f g : Field) : Field := (transverse p*f)*(transverse p*g)

lemma current_rule (hf : ContDiff ℝ ∞ f) (hp : compactLine p) (V : Field) (x : Pt) :
    (dx (current p f (dx f)) + dy (current p f (dy f))) x =
      E V (jet (transverse p*f)) x -
        ((transverse p*f) x * (transverse p*op V f) x + (transverse (deriv p)*f) x^2) := by
  have ht : Differentiable ℝ (transverse p) := (hp.1.comp contDiff_snd).differentiable (by simp)
  have hd := hf.differentiable (by simp)
  have hx := (dx_smooth hf).differentiable (by simp)
  have hy := (dy_smooth hf).differentiable (by simp)
  simp only [current,E,jet,op,lap,dx_mul (ht.mul hd) (ht.mul hx),dy_mul (ht.mul hd) (ht.mul hy),
    dx_cut hd hp,dx_cut hx hp,dy_cut hd hp,dy_cut hy hp,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring

lemma localize (hf : Regular f) (hp : compactLine p) (hi : Integrable (E V (jet (transverse p*f))))
    (hs : MemLp (transverse p*op V f) 2) :
    (∫ x, E V (jet (transverse p*f)) x) =
      MovingTest.pair (transverse p*f) (transverse p*op V f) +
        sqMass univ (transverse (deriv p)*f) := by
  have ht : ContDiff ℝ ∞ (transverse p) := hp.1.comp contDiff_snd
  have ha := cut_mem hf.val hp
  have hb := cut_mem hf.val hp.der
  have hc := ha.integrable_mul hs
  have hd : Integrable (fun x => (transverse p*f) x * (transverse p*op V f) x +
      (transverse (deriv p)*f) x ^ 2) := hc.add hb.integrable_sq
  have he : dx (current p f (dx f)) + dy (current p f (dy f)) =
      E V (jet (transverse p*f)) - (fun x => (transverse p*f) x * (transverse p*op V f) x +
      (transverse (deriv p)*f) x ^ 2) := funext (current_rule hf.smooth hp V)
  have hx : ContDiff ℝ ∞ (current p f (dx f)) :=
    (ht.mul hf.smooth).mul (ht.mul (dx_smooth hf.smooth))
  have hy : ContDiff ℝ ∞ (current p f (dy f)) :=
    (ht.mul hf.smooth).mul (ht.mul (dy_smooth hf.smooth))
  have hz := divergence_zero hx hy (ha.integrable_mul (cut_mem hf.x hp))
    (ha.integrable_mul (cut_mem hf.y hp)) (he.symm ▸ hi.sub hd)
  rw [he,integral_sub' hi hd,sub_eq_zero] at hz
  rw [hz,sqMass,Measure.restrict_univ]
  exact integral_add hc hb.integrable_sq

end Tangential.Transverse

