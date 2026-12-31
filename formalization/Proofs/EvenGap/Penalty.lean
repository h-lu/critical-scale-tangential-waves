module
public import Proofs.EvenGap.Remove

/-! The negative scalar direction and a quantitative one-moment bound. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin

variable {c : Cells} {W : Field} {T δ : ℝ} {v : Jet}

lemma wave_energy (h : Ends.Facts c W T) (hv : CellForm (some T) v) :
    energy (some T) (c.U W) (jet W) v = -pair (some T) v.1 (W*W) := by
  have hw := h.wave.1.core h.lines.isUpper h.wave.2.2.1
  have he := (hw.strong h.wave.2.1 h.lines.isUpper).weak hv
  rw [h.wave.1.square] at he
  have h1 := hv.qpair (hw.form h.wave.2.1) h.lines.1.lift
  have h2 := hv.l2.integrable_mul (hw.mul hw).l2
  have hh (x) : cross (c.U W) v (jet W) x =
      cross (liftLine c.upper) v (jet W) x - 2*(v.1 x*(W*W) x) := by
    simp only [cross,jet,Cells.U,Pi.sub_apply,Pi.mul_apply]
    ring
  rw [energy_comm,energy]
  simp_rw [hh]
  change IntegrableOn (fun x => v.1 x * (W*W) x) (region (some T)) at h2
  rw [integral_sub h1 (h2.const_mul _),integral_const_mul]
  unfold energy pair at he
  unfold pair
  linarith only [he]

lemma wave_bound (h : Ends.Facts c W T) :
    c.μ^2 * cellMass (some T) (jet W) ≤ pair (some T) W (W*W) := by
  have hw := h.wave.1.core h.lines.isUpper h.wave.2.2.1
  have hv := hw.form h.wave.2.1
  have hb := h.lines.upper_gap hv
  rw [← energy_self,(hw.strong h.wave.2.1 h.lines.isUpper).weak hv,h.wave.1.square] at hb
  exact hb

lemma mass_shift {t : Option ℝ} {u : Jet} (hu : CellForm t u) (hv : CellForm t v) (a : ℝ) :
    cellMass t v / 2 ≤ cellMass t (a • u + v) + a^2 * cellMass t u := by
  rw [cellMass,cellMass,cellMass,sqMass,sqMass,sqMass,← integral_div,
    ← integral_const_mul,← integral_add (((hu.smul a).add hv).int_mass)
      (hu.int_mass.const_mul _)]
  apply integral_mono (hv.int_mass.div_const _) ((((hu.smul a).add hv).int_mass).add
    (hu.int_mass.const_mul _))
  intro x
  change v.1 x ^ 2 / 2 ≤ (a * u.1 x + v.1 x)^2 + a^2 * u.1 x ^ 2
  nlinarith only [sq_nonneg (a*u.1 x + v.1 x/2)]

lemma algebra {m n r q a d K b : ℝ} (hd : 0 < d) (hk : 0 < K)
    (hu : d*m ≤ K/2) (hv : n/2 ≤ r+a^2*m)
    (h : d*r ≤ a^2 * -K + 2*a * -b + q) :
    (d/2*n - q)*K ≤ 2*b^2 := by
  have hh : d/2*n - q ≤ -(a^2*K)/2 - 2*a*b := by
    linarith only [h,mul_le_mul_of_nonneg_left hv hd.le,mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
  apply (mul_le_mul_of_nonneg_right hh hk.le).trans
  nlinarith only [sq_nonneg (a*K + 2*b)]

lemma penalty (h : Ends.Facts c W T) (hi : Isolated c W T δ) (hd : 0 < δ)
    (he : δ ≤ c.μ^2/2) (hv : CellForm (some T) v) (hs : Mirror T v.1) :
    (δ/2 * cellMass (some T) v - cellQ (some T) (c.U W) v) *
      pair (some T) W (W*W) ≤ 2 * pair (some T) v.1 (W*W)^2 := by
  have hu := (h.wave.1.core h.lines.isUpper h.wave.2.2.1).form h.wave.2.1
  have hm := positive_mass hu h.var.allowed h.wave.1.2.2
  have hk := (mul_pos (sq_pos_of_pos h.lines.mu_pos) hm).trans_le (wave_bound h)
  have hq : cellQ (some T) (c.U W) (jet W) = -pair (some T) W (W*W) :=
    (energy_self ..).symm.trans (wave_energy h hu)
  have hm' : Mirror T W := fun p _ => Repeat.mirror h.wave.2.2.1 h.wave.2.2.2.1 p.1 p.2
  obtain ⟨a,ha⟩ := remove h hi hd hu hm' hm (hq.trans_le (neg_nonpos.mpr hk.le)) hv hs
  rw [cellQ_linear h.matched hu hv,hq,wave_energy h hv] at ha
  exact algebra hd hk (by linarith only [wave_bound h,mul_le_mul_of_nonneg_right he hm.le])
    (mass_shift hu hv a) ha

end Tangential.EvenGap

