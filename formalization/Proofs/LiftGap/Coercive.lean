module
public import Proofs.LiftGap.Optimize

/-! Control of the squared derivative moment by the full transverse form away from the line bifurcation. -/
@[expose] public noncomputable section
namespace Tangential.LiftGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation HalfGap Ends EvenGap WholeGap
open Transverse MovingTest GrowingFlux

def Coercive (c : Cells) (W Z : Field) (d : ℝ) :=
  ∀ v, CellForm none v → (∀ᵐ z : ℝ, proj Z v.1 z = 0) → compactLine (proj (dy Z) v.1) →
    d * sqMass univ v.1 + 4 * penalty Z v.1 ≤ frozenQ c W v

variable {c : Cells} {W U Z V f : Field} {v : Jet} {p q r : Line} {ε : ℝ}

lemma err_expand (hp : compactLine p) (hq : Continuous q) (hr : compactLine r) :
    (∫ z, errorSq (deriv p) q (fun z => 2*r z) z) =
      (∫ z, (deriv p z*q z)^2) + 4 * (∫ z, r z ^ 2) -
      4 * ∫ z, deriv p z * q z * r z := by
  have hc : Continuous (deriv p*q) := hp.der.1.continuous.mul hq
  have hs : HasCompactSupport (deriv p*q) := hp.der.2.mul_right
  have h1 := line_sq_int hc hs
  have h2 := (line_sq_int hr.1.continuous hr.2).const_mul 4
  have h3 := ((hc.mul hr.1.continuous).integrable_of_hasCompactSupport hs.mul_right
    (μ:=volume)).const_mul 4
  erw [← integral_const_mul,← integral_const_mul (4:ℝ),← integral_add h1 h2,
    ← integral_sub (h1.add h2) h3]
  exact integral_congr_ae (Eventually.of_forall fun _ => by
    simp only [errorSq,Pi.mul_apply,Pi.add_apply]; ring)

lemma vanish (a : Translation V Z U) (f : Field) (z : ℝ) (hz : proj Z U z = 0) :
    proj (dy Z) f z = 0 := by
  have he (s) : dy Z (s,z) = 0 := by
    have hh := a.identity (s,z)
    rw [a.scalar] at hh
    simp only [hz,zero_mul,zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero two_ne_zero (a.simple hz))
  simp only [proj,he,mul_zero,integral_zero]

theorem away (hc : c.Planar) (hε : 0 < ε) :
    ∃ d > 0, ∀ W Z, PositiveCell c.upper W → Varies W → Direction c W Z →
      c.stress W 0 ≤ c.HStar-ε → Coercive c W Z d := by
  obtain ⟨d,hd,hg⟩ := lift_gap hc hε
  refine ⟨d,hd,fun W Z hw ht hz hs v hv ho hr => ?_⟩
  let U := dy (c.normalized W)
  have a : Translation (potential c W) Z U := translation hc.1 hw ht hz
  obtain ⟨B,_,hB⟩ := size_bound a.rapid
  have hb (t) := (signed_bound a t).1.trans (hB t)
  have hr' : compactLine (fun z => 2 * proj (dy Z) v.1 z) :=
    ⟨contDiff_const.mul hr.1,hr.2.mul_left (f:=fun _ => 2)⟩
  apply sub_nonpos.mp
  refine optimize a.signed hb hr' (fun z he => by rw [vanish a _ z he,mul_zero]) ?_
  intro p hp
  have hf := (cut_probe a.rapid hp).2
  have hh := hg W Z hw ht hz hs v (v+jet (transverse p*U)) hv (hv.add hf) ho ⟨p,hp,rfl⟩
  rw [quad_add hc.1 hw hv hf,cut_energy hc.1 hw a hp,cut_cross a hv ho hp] at hh
  rw [err_expand hp a.signed.continuous hr,Transverse.penalty]
  linarith only [hh]

end Tangential.LiftGap

