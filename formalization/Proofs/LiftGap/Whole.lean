module
public import Proofs.LiftGap.Motion

/-! Tiling the covering plane without changing the constant in the half-cell bound. -/
@[expose] public noncomputable section
namespace Tangential.LiftGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation HalfGap Ends EvenGap WholeGap

variable {c : Cells} {W : Field} {d l ε : ℝ}

lemma wave_lift (h : Facts c W (2*l)) (he : EvenGap.Estimate (slab l) c W d) (hd : 0 < d) :
    Lift d (c.U W) (dy W) := by
  have hh (v w : Jet) (hv : CellForm none v) (hw : CellForm none w) (ho : Orth univ (dy W) v.1)
      (hm : Move (dy W) v w) : 0 ≤ ∫ x in slab l, defect d (c.U W) v w x := by
    rw [defect_eq h.matched hv hw]
    exact sub_nonneg.mpr (wave_half h he hd hv hw ho hm)
  have hx (p : Pt) : dy W p = -1 * dy W (R (2*l) p) := by
    have he := congrFun h.mode.allowed.2 (p.1,-p.2)
    simp only [shift,h.odd] at he
    simp only [R,sub_eq_neg_add,he,neg_one_mul,neg_neg]
  apply by_defect h.matched
  intro v w hv hw ho hm
  apply partition (mul_pos two_pos h.pos) (defect_int h.matched hv hw)
  intro k
  let a := k • (2*l)
  let v' := shiftJet v a
  let w' := shiftJet w a
  have hv' := translate hv a
  have hw' := translate hw a
  have ho' := shift_orth ho a
  have hm' := hm.shifted a
  rw [show shift (dy W) a = dy W from h.mode.allowed.2.smul_int k] at ho' hm'
  have ht : shift (defect d (c.U W) v w) a = defect d (c.U W) v' w' := by
    change defect d (shift (c.U W) a) v' w' = _
    rw [show shift (c.U W) a = c.U W from h.per.smul_int k]
  rw [ht,slab_integral (f:=defect d (c.U W) v' w') (defect_int h.matched hv' hw').integrableOn]
  simp_rw [defect_back (d:=d) (reflect_eq h.sym h.per) v' w']
  rw [integral_add (defect_int h.matched hv' hw').integrableOn
    (defect_int h.matched (reverse hv' _) (reverse hw' _)).integrableOn]
  exact add_nonneg (hh _ _ hv' hw' ho' hm')
    (hh _ _ (reverse hv' _) (reverse hw' _) (back_orth ho' hx) (hm'.backed hx))

lemma pulse_lift (hc : c.Planar) (he : EvenGap.Estimate Ends.H c c.Q d) (hd : 0 < d) :
    Lift d (c.U c.Q) (dy c.Q) := by
  have hq := hc.2.2.2.1
  have hp := ((hq.2.1 _).mpr rfl).1.1
  have hu := (hc.1.matched_iff _).mpr (.inr hp)
  have hh (v w : Jet) (hv : CellForm none v) (hw : CellForm none w) (ho : Orth univ (dy c.Q) v.1)
      (hm : Move (dy c.Q) v w) : 0 ≤ ∫ x in Ends.H, defect d (c.U c.Q) v w x := by
    rw [defect_eq hu hv hw]
    exact sub_nonneg.mpr (pulse_half hc he hd hv hw ho hm)
  have hs (p : Pt) : c.U c.Q (R 0 p) = c.U c.Q p := by
    simp only [Cells.U,R,zero_sub,Pi.sub_apply,liftLine,hq.2.2.1 _ _]
  have hx (p : Pt) : dy c.Q p = -1 * dy c.Q (R 0 p) := by
    simp only [R,zero_sub,hq.2.2.1.odd (hp.1.1.differentiable (by decide)),neg_one_mul,neg_neg]
  apply by_defect hu
  intro v w hv hw ho hm
  rw [plane_int (defect_int hu hv hw)]
  simp_rw [defect_back hs v w]
  exact add_nonneg (hh _ _ hv hw ho hm)
    (hh _ _ (reverse hv _) (reverse hw _) (back_orth ho hx) (hm.backed hx))

theorem unscaled (hc : c.Planar) (hε : 0 < ε) :
    ∃ d > 0, ∀ W, Matched (c.U W) → Varies W → c.stress W 0 ≤ c.HStar-ε →
      Lift d (c.U W) (dy W) := by
  obtain ⟨d,hd,hp,hw⟩ := EvenGap.estimates hc hε
  refine ⟨d,hd,fun W hu hv hs => ?_⟩
  rcases matched_cases hc hu with he|he|⟨z,rfl⟩|⟨L,hL,z,rfl⟩
  · obtain ⟨s,t,t',hne⟩ := hv
    exact (hne (by rw [he]; rfl)).elim
  · obtain ⟨s,t,t',hne⟩ := hv
    exact (hne (by rw [he]; rfl)).elim
  · have hq := ((hc.2.2.2.1.2.1 _).mpr rfl).1.1
    rw [dy_shift (hq.1.1.differentiable (by decide))]
    exact (pulse_lift hc hp hd).shifted z
  · have h : Wave c.upper (c.W L) (2*(L/2)) := by
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact (hc.2.2.2.2.1.1 L hL).1
    rw [hc.1.stress_shift h.1] at hs
    rw [dy_shift (h.1.1.1.differentiable (by decide))]
    exact (wave_lift (facts hc h) (hw h hs) hd).shifted z

end Tangential.LiftGap

