module
public import Proofs.MovingTest.Cutoff

/-! Weak second derivatives of the scalar projections, with no boundary term at normal infinity. -/
@[expose] public noncomputable section
namespace Tangential.MovingTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak Rates

variable {f g R V : Field} {p q r : Line} {η : ℝ} {u : Jet}

lemma Reduced.extend (h : Reduced V R η u) (hf : Good f) (hs : CompactZ f) :
    pair u.1 (op V f) = forcing V R η u f := by
  have hp := h.rhs_pair hf hs
  have h1 := op_lim (val h.form) h.potential hf hs
  have h2 := pair_lim hp.1 cutoff_lim
  rw [mul_one,hp.2] at h2
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  have hd := (contDiff_line (cutoff_compact n).1).mul hf.smooth
  have hc := compact_x hs (cutoff_compact n)
  exact (h.rhs_pair (good_of_rapid (compact_rapid hd hc)) (of_compact hc)).2.trans (h.eq _ hd hc).symm

lemma loc_mul (hp : LocallyIntegrable p volume) (hq : Continuous q) :
    LocallyIntegrable (p*q) volume :=
  locallyIntegrable_iff.mpr fun _ hK =>
    (hp.integrableOn_isCompact hK).mul_continuousOn hq.continuousOn hK

lemma line_sub (hp : LocallyIntegrable p volume) (hq : LocallyIntegrable q volume)
    (hr : compactLine r) : line (p-q) r = line p r - line q r := by
  simp only [line,Pi.sub_apply,sub_mul]
  exact integral_sub (line_int hp hr) (line_int hq hr)

lemma line_proj_cut (p q : Line) (f g : Field) :
    line q (proj g (transverse p*f)) = line (q*proj g f) p := by
  simp only [line,proj,Pi.mul_apply,transverse,mul_assoc,integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

def correction (V R : Field) (η : ℝ) (q d e : Line) (f : Field) : Line :=
  (1-η) • (q*proj (op V R) f - (2:ℝ) • (d*proj (dy R) f) - e*proj R f)

def accel (V R : Field) (η : ℝ) (u : Jet) (f : Field) : Line :=
  proj (op V f) u.1 + (2:ℝ) • speed (dy f) u -
    correction V R η (proj R u.1) (speed R u) (extra V R u) f

lemma Reduced.project (h : Reduced V R η u) (hf : Good f) :
    let G := correction V R η (proj R u.1) (speed R u) (extra V R u) f
    LocallyIntegrable G volume ∧ ∀ p, compactLine p →
      forcing V R η u (transverse p*f) = line G p := by
  have hq := loc_mul (proj_loc (val h.form) h.axis)
    (((h.axis.operator h.potential).projected hf).continuous)
  have hd := (loc_mul (speed_loc h.form h.axis) (h.axis.y.projected hf).continuous).smul (2:ℝ)
  have he := loc_mul h.loc (h.axis.projected hf).continuous
  refine ⟨((hq.sub hd).sub he).smul _,fun p hp => ?_⟩
  simp only [forcing,correction,line_smul,line_sub (hq.sub hd) he hp,line_sub hq hd hp,line_proj_cut]

lemma Reduced.second (h : Reduced V R η u) (hf : Good f) :
    LocallyIntegrable (accel V R η u f) volume ∧
    LineForm.Weak (speed f u) (accel V R η u f) := by
  have ha := proj_loc (val h.form) (hf.operator h.potential)
  have hb := (speed_loc h.form hf.y).smul (2:ℝ)
  have hc := h.project hf
  have hi : LocallyIntegrable (accel V R η u f) volume := (ha.add hb).sub hc.1
  refine ⟨hi,(weak_iff (speed_loc h.form hf) hi).mpr fun p hp => ?_⟩
  have he := h.extend (hf.mul_left (transverse_growth hp)) (compactZ hp _)
  rw [pair_op h.form h.potential hf hp,hc.2 _ hp] at he
  rw [accel,line_sub (ha.add hb) hc.1 hp,line_add ha hb hp,line_smul]
  linarith only [he]

end Tangential.MovingTest

