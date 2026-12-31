module
public import Proofs.Pulse.Energy

/-! For pulses and periodic solutions the infinitesimal translation is
in the full form domain and the classical nullspace. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory
open scoped ContDiff
variable {V : Line} {W : Field} {t : Option ℝ} {T : ℝ}

lemma PositiveCell.lap_dy_eq (hw : PositiveCell V W) (hV : IsUpper V) (x : Pt) :
    lap (dy W) x = 2*(V x.1-W x)*dy W x := by
  have he : lap W = (2:ℝ) • (liftLine V * W) - W*W := by
    funext y
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine]
    linarith [hw.1.2 y]
  have hd := hw.1.1.differentiable (by decide)
  have hv := (contDiff_line hV.matched.1).differentiable (by decide)
  have hh : Differentiable ℝ ((2:ℝ) • (liftLine V * W)) := (hv.mul hd).const_smul (2:ℝ)
  rw [lap_dy (hw.smooth hV),he,dy_sub hh (hd.mul hd),dy_smul,dy_mul hv hd,dy_mul hd hd,dy_line]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine,Pi.zero_apply]
  ring

lemma PositiveCell.dy_mode (hw : PositiveCell V W) (hV : IsUpper V)
    (ha : Allowed t W) (he : FiniteEnds t W) :
    StrongMode t (liftLine V-W) 0 (dy W) := by
  have h := (hw.localized hV he 3).second
  have hd := hw.1.1.differentiable (by decide)
  refine ⟨c2 h.smooth,h.form (ha.dy hd),h.first.first.loc.l2,h.second.second.loc.l2,fun x => ?_⟩
  rw [hw.lap_dy_eq hV,Pi.sub_apply,liftLine]
  ring

lemma PositiveCell.dy_kernel (hw : PositiveCell V W) (hV : IsUpper V)
    (ha : Allowed t W) (he : FiniteEnds t W) :
    CellKernel t (liftLine V-W) (dy W) := by
  simpa only [zero_div,sub_zero] using (hw.dy_mode hV ha he).kernel

lemma PositiveCell.max_normal (hw : PositiveCell V W) (hV : IsUpper V) (s z : ℝ) :
    W (s,z) ≤ W (0,z) := by
  have h (a : ℝ) (ha : 0 < a) : W (a,z) < W (0,z) := by
    obtain ⟨x,hx,he⟩ := mv_step (u := fun y => W (y,z)) (v := fun y => dx W (y,z))
      (fun y _ => slice_x (hw.1.1.differentiable (by decide)) (y,z)) ha
    rw [sub_zero] at he
    exact sub_neg.mp (he.trans_lt (mul_neg_of_pos_of_neg ha ((hw.normal hV).2.2 x z hx.1)))
  rcases lt_trichotomy s 0 with hs|rfl|hs
  · simpa only [(hw.normal hV).2.1] using (h (-s) (neg_pos.mpr hs)).le
  · exact le_rfl
  · exact (h _ hs).le

lemma Varies.dy_ne (h : Varies W) (hd : Differentiable ℝ W) : dy W ≠ 0 :=
  fun he => not_varies_of_dy hd he h

lemma EvenZ.odd (h : EvenZ W) (hd : Differentiable ℝ W) (s z : ℝ) :
    dy W (s,-z) = -dy W (s,z) :=
  neg_deriv_even (w := fun t => W (s,t)) (fun t => (slice_y hd (s,t)).differentiableAt)
    (h s) z

lemma EvenZ.dy_zero (h : EvenZ W) (hd : Differentiable ℝ W) (s : ℝ) :
    dy W (s,0) = 0 := by
  have hh := h.odd hd s 0
  rw [neg_zero] at hh
  linarith

lemma Least.shift (h : Least W T) (a : ℝ) : Least (Tangential.shift W a) T := by
  refine ⟨h.1,h.2.1.shift _,fun t ht hp => h.2.2 t ht ?_⟩
  simpa only [← shift_add,neg_add_cancel,shift_zero] using hp.shift (-a)

namespace Wave
variable (h : Wave V W T)
include h

lemma strict (s : ℝ) : StrictAntiOn (fun t => W (s,t)) (Icc 0 (T/2)) := by
  intro z hz t ht hzt
  obtain ⟨x,hx,he⟩ := mv_step (u := fun y => W (s,y)) (v := fun y => dy W (s,y))
    (fun y _ => slice_y (h.1.1.1.differentiable (by decide)) (s,y)) hzt
  exact sub_neg.mp (he.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hzt)
    (h.2.2.2.2 _ x ⟨hz.1.trans_lt hx.1,hx.2.trans_le ht.2⟩)))

lemma peak (s z : ℝ) (hz : z ∈ Ioo 0 T) : W (s,z) < W (s,0) := by
  have ht := half_pos h.2.1
  rcases le_total z (T/2) with hx|hx
  · exact h.strict s ⟨le_rfl,ht.le⟩ ⟨hz.1.le,hx⟩ hz.1
  have he : W (s,z) = W (s,T-z) := by
    have hp := congrFun h.2.2.1 (s,-(T-z))
    simpa only [shift,show -(T-z)+T = z by ring,h.2.2.2.1 s (T-z)] using hp
  rw [he]
  exact h.strict s ⟨le_rfl,ht.le⟩ ⟨sub_nonneg.mpr hz.2.le,by linarith⟩ (sub_pos.mpr hz.2)

lemma least : Least W T := by
  refine ⟨h.2.1,h.2.2.1,fun t ht hp => le_of_not_gt fun hlt => ?_⟩
  exact (h.peak 0 t ⟨ht,hlt⟩).ne (by simpa [shift] using congrFun hp (0,0))

lemma centered (hV : IsUpper V) : Centered W := by
  refine ⟨0,fun x => (h.1.max_normal hV x.1 x.2).trans ?_⟩
  obtain ⟨z,hz,he⟩ := (h.2.2.1.fiber 0).exists_mem_Ico h.2.1 x.2 0
  rw [zero_add] at hz
  change W (0,x.2) = W (0,z) at he
  rw [he]
  rcases hz.1.eq_or_lt with hx|hx
  · rw [← hx]
  · exact (h.peak _ _ ⟨hx,hz.2⟩).le

lemma dy_half (s : ℝ) : dy W (s,T/2) = 0 := by
  have hd := h.1.1.1.differentiable (by decide)
  have hp := congrFun (h.2.2.1.dy hd) (s,-(T/2))
  simp only [shift,show -(T/2)+T = T/2 by ring,h.2.2.2.1.odd hd] at hp
  linarith

end Wave
end Tangential

