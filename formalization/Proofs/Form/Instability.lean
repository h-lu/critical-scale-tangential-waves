module
public import Proofs.Form.Variation

/-! The only semistable solution is the upper line. In fact a single
weighted variation has Rayleigh quotient at most minus V(0). -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped ContDiff Topology
variable {t : Option ℝ} {p V : Line} {d : ℝ} {W U : Field}

lemma Weight.identity (h : Weight t p d) (hw : PositiveCell V W) (x : Pt) :
    let v := jet (transverse p * W)
    2*(dx (fluxX p W) x + dy (fluxY p W) x) - density (liftLine V - W) v x =
      v.2.1 x ^ 2 + v.2.2 x ^ 2 + 2*V x.1*v.1 x ^ 2 -
        2*(dy (transverse p) x)^2*(W x)^2 := by
  have hd := hw.1.1.differentiable (by decide)
  dsimp only [jet,density]
  rw [flux_eq h hw.1.1,show lap W x = 2*V x.1*W x-W x^2 by linarith [hw.1.2 x],
    dx_mul h.diff hd,dy_mul h.diff hd,dx_transverse]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.zero_apply,Pi.sub_apply,liftLine]
  ring

lemma Weight.pointwise (h : Weight t p d) (hw : PositiveCell V W) (hV : IsUpper V)
    (hd : 2*d^2 ≤ V 0) (x : Pt) :
    let v := jet (transverse p * W)
    density (liftLine V - W) v x + V 0 * v.1 x ^ 2 ≤
      2*(dx (fluxX p W) x + dy (fluxY p W) x) := by
  let v := jet (transverse p * W)
  have h1 : |dy (transverse p) x| ≤ d * transverse p x := h.slope x.2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs,mul_pow] at h2
  have h3 : 2 * (dy (transverse p) x)^2 * (W x)^2 ≤ V 0 * v.1 x ^ 2 := by
    change _ ≤ V 0 * (transverse p x * W x)^2
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (W x)),
      mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg (transverse p x)) (sq_nonneg (W x)))]
  have h4 := mul_le_mul_of_nonneg_right (hV.minimum x.1) (sq_nonneg (v.1 x))
  linarith only [h.identity hw x, h3,h4,sq_nonneg (v.2.1 x),sq_nonneg (v.2.2 x)]

lemma Weight.negative (h : Weight t p d) (hw : PositiveCell V W) (hV : IsUpper V)
    (ha : Allowed t W) (hd : 2*d^2 ≤ V 0) :
    Negative t (liftLine V-W) (jet (transverse p * W)) := by
  let v := jet (transverse p * W)
  have hv : CellForm t v := h.form hw hV ha
  have hm := positive_mass hv ha (fun x => mul_pos (h.pos x.2) (hw.2.2 x))
  obtain ⟨hx,hy,hp⟩ := h.flux hw hV ha
  have hu : Matched (liftLine V-W) :=
    (hV.matched.sub_iff W).mpr ⟨hw.1,hw.2.1⟩
  have hq := hv.int_density hu
  have hi : IntegrableOn (fun x => V 0*v.1 x ^ 2) (region t) := hv.int_mass.const_mul _
  have hj : IntegrableOn (fun x => 2*(dx (fluxX p W) x + dy (fluxY p W) x)) (region t) :=
    (hx.2.2.1.integrable.add hy.2.2.2.integrable).const_mul _
  have hle : cellQ t (liftLine V-W) v + V 0 * cellMass t v ≤ 0 := by
    rw [q_eq,cellMass,sqMass,← integral_const_mul,← integral_add hq hi]
    exact (integral_mono (hq.add hi) hj (fun x => h.pointwise hw hV hd x)).trans_eq
      (hx.div_zero hy hp)
  refine ⟨hv,hm,?_⟩
  change cellQ t (liftLine V-W) v < 0 * cellMass t v
  linarith [mul_pos (hV.pos 0) hm]

theorem PositiveCell.instability (hw : PositiveCell V W) (hV : IsUpper V) (ha : Allowed t W) :
    ∃ v, Negative t (liftLine V-W) v := by
  have hv := hV.pos 0
  let d := Real.sqrt (V 0/2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨p,hp⟩ := Weight.exists_weight hd ha
  refine ⟨_,hp.negative hw hV ha ?_⟩
  rw [show d^2 = V 0/2 from Real.sq_sqrt (by positivity)]
  linarith

theorem Matched.semistable (hu : Matched U) (hV : IsUpper V) (ha : Allowed t U) :
    (∀ v, CellForm t v → 0 ≤ cellQ t U v) ↔ U = liftLine V := by
  refine ⟨fun hs => ?_,fun he v _ => he ▸ upper_nonnegative hV t v⟩
  have hur : Matched (liftLine V-(liftLine V-U)) := by simpa
  rcases (hV.matched.reduction (fun x => (hV.pos x).le) _).mp hur with hz|hw
  · exact (sub_eq_zero.mp hz).symm
  obtain ⟨v,hv⟩ := hw.instability hV (ha.sub_line V)
  rw [sub_sub_cancel] at hv
  exact ((hs v hv.1).not_gt (by simpa using hv.2.2)).elim

end Tangential

