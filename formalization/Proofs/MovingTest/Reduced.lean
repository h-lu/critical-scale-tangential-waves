module
public import Proofs.MovingTest.Reflect

/-! Eliminate the reflected jet without differentiating its weak normal representative. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g R W V : Field} {v : Double} {c : Cells} {η : ℝ} {p q : Line}

def forcing (V R : Field) (η : ℝ) (u : Jet) (f : Field) : ℝ :=
  (1-η)*(line (proj R u.1) (proj (op V R) f) - 2 * line (speed R u) (proj (dy R) f) -
    line (extra V R u) (proj R f))

structure Reduced (V R : Field) (η : ℝ) (u : Jet) : Prop where
  potential : Moderate V
  axis : Good R
  unit : ∀ z, proj R R z = 1
  form : localForm u
  loc : LocallyIntegrable (extra V R u) volume
  eq : ∀ f : Field, ContDiff ℝ ∞ f → HasCompactSupport f → pair u.1 (op V f) = forcing V R η u f

lemma line_smul (p q : Line) (a : ℝ) : line (a • p) q = a * line p q := by
  simp only [line,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

lemma pairing_reflect (hu : localForm v.2) (hV : Moderate (potential c W))
    (hR : Good R) (hf : Good f) (hs : CompactZ f) :
    (∫ x, pairing c W v.2 (reflect R f) x) =
    2*pair v.2.1 (op (potential c W) (transverse (proj R f)*R)) -
    pair v.2.1 (op (potential c W) f) := by
  let g := transverse (proj R f)*R
  have hp := hs.projected hf hR
  have hg : Good g := hR.mul_left (transverse_growth hp)
  have hc : CompactZ g := compactZ hp _
  have he : reflect R f = g+g-f := by
    ext x
    simp only [reflect,g,transverse,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
    ring
  have ho : op (potential c W) (g+g-f) =
      op (potential c W) g + op (potential c W) g - op (potential c W) f := by
    ext x
    simp only [op,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,
      lap_sub (c2 (hg.add hg).smooth).contDiffAt (c2 hf.smooth).contDiffAt,
      lap_add (c2 hg.smooth).contDiffAt (c2 hg.smooth).contDiffAt]
    ring
  have ht := (hg.operator hV).test (hc.operator _)
  rw [he,pairing_eq hu hV ((hg.add hg).sub hf) ((hc.add hc).sub hs),ho,
    pair_sub (val hu) (ht.add ht) ((hf.operator hV).test (hs.operator _)),pair_add (val hu) ht ht,
    two_mul]

theorem reduce (h : WeakZero c W R η v) (hV : Moderate (potential c W))
    (hR : Good R) (hn : ∀ z, proj R R z = 1) : Reduced (potential c W) R η v.1 := by
  have he := extra_eq h hR hn hV
  have hl := proj_loc (val h.2.1) (hR.operator hV)
  have hk := speed_loc h.2.1 hR.y
  refine ⟨hV,hR,hn,h.1,(hl.add (hk.smul (2:ℝ))).congr he.symm,fun f hd hc => ?_⟩
  have hf := good_of_rapid (compact_rapid hd hc)
  have hs := of_compact hc
  have hp := hs.projected hf hR
  have hh := (h.2.2.2.2 f hd hc).2.2
  dsimp only [mean] at hh
  rw [pairing_eq h.1 hV hf hs,pairing_reflect h.2.1 hV hR hf hs,
    reflect_pair h hR (hf.operator hV) (hs.operator _),proj_op_line h.1 hR hf hV hs,
    pair_op h.2.1 hV hR hp,line_congr (reflect_speed h hR hn).1] at hh
  rw [forcing,line_congr he,line_add hl (hk.smul (2:ℝ)) hp,line_smul]
  linarith only [hh]

end Tangential.MovingTest

