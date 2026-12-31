module
public import Proofs.Sections.Comparison

/-! Strict cross difference for both elliptic coefficients. This uses
the equation at a putative interior zero of the mixed derivative. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff
variable {S : Set ℝ} {W : Field} {V : Line}

lemma dx_neg (f : Field) : dx (-f) = -dx f := funext fun _ => deriv.neg

namespace Sections

lemma mixed_pos (hw : PositiveCell V W) (hV : IsUpper V) (hs : HalfStrip W S)
    {x : Pt} (hx : x ∈ box S) : 0 < dx (dy W) x := by
  have ha := hw.axial hV
  have hl (y : Pt) (hy : y ∈ box S) : 0 ≤ dx (dy W) y := by
    have hh : 0 ≤ radial (-dy W) y :=
      Radial.velocity hw hV hs 1 y (mem_Ioi.mp hy.1).le (interior_subset hy.2)
    have he := ha.dy.neg.coord y
    rw [dx_neg,Pi.neg_apply,neg_neg] at he
    exact (mul_nonneg (mem_Ioi.mp hy.1).le hh).trans_eq he
  refine (hl x hx).lt_of_ne ?_
  intro h0
  have hm : IsLocalMin (dx (dy W)) x := by
    filter_upwards [open_box.mem_nhds hx] with y hy
    exact h0.ge.trans (hl y hy)
  have hh := lap_nonneg (dx_smooth ha.dy.smooth).continuous.continuousAt hm
  have he : lap (dy W) = (2:ℝ) • (dy W * (liftLine V - W)) := by
    ext y
    rw [hw.lap_dy_eq hV]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.sub_apply,liftLine]
    ring
  rw [lap_dx ha.dy.smooth,he,dx_smul,dx_mul ha.dy.diff (hV.axial.sub ha).diff,
    dx_sub hV.axial.diff ha.diff] at hh
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,← h0,
    zero_mul,zero_add] at hh
  have h1 : 0 < dx (liftLine V) x - dx W x :=
    sub_pos.mpr (((hw.normal hV).2.2 x.1 x.2 hx.1).trans (hV.increasing x.1 hx.1))
  exact (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2)
    (mul_neg_of_neg_of_pos (hs.pos x.1 x.2 hx.2) h1)).not_ge hh

lemma cross (hw : PositiveCell V W) (hV : IsUpper V) (hs : HalfStrip W S)
    {x : Quad} (hx : x ∈ box S ×ˢ box S) (ho : x ∈ ordered true) :
    W (x.1.1,x.2.2) + W (x.2.1,x.1.2) < W x.1 + W x.2 := by
  obtain ⟨⟨s,z⟩,⟨t,w⟩⟩ := x
  have ha := hw.axial hV
  have hz : z < w := ho.2
  have hs' : s < t := ho.1
  obtain ⟨u,hu,he⟩ := mv_step
    (u := fun a => W (t,a) - W (s,a)) (v := fun a => dy W (t,a) - dy W (s,a))
    (fun a _ => (slice_y ha.diff (t,a)).fun_sub (slice_y ha.diff (s,a))) hz
  obtain ⟨v,hv,hh⟩ := mv_step (u := fun b => dy W (b,u)) (v := fun b => dx (dy W) (b,u))
    (fun b _ => slice_x ha.dy.diff (b,u)) hs'
  have hu' : u ∈ interior S := by
    have hz' : z ∈ interior S := hx.1.2
    have hw' : w ∈ interior S := hx.2.2
    rcases hs.span with rfl|⟨d,_,rfl⟩
    · rw [interior_Ici] at hz' ⊢
      exact lt_trans hz' hu.1
    rw [interior_Icc] at hz' hw' ⊢
    exact ⟨hz'.1.trans hu.1,hu.2.trans hw'.2⟩
  have hp := mixed_pos hw hV hs (x := (v,u))
    ⟨lt_trans (show 0 < s from hx.1.1) hv.1,hu'⟩
  have hq : 0 < dy W (t,u) - dy W (s,u) := (mul_pos (sub_pos.mpr hs') hp).trans_eq hh.symm
  dsimp only
  linarith only [he,mul_pos (sub_pos.mpr hz) hq]

lemma delta_sign (hw : PositiveCell V W) (hV : IsUpper V) (hs : HalfStrip W S)
    (a : ℝ) (ha : 0 < a) :
    ∀ x ∈ box S ×ˢ box S, x ∈ ordered true →
      0 < delta (fun y => 2*V y.1-a*W y) x := by
  intro x hx ho
  unfold delta
  linarith only [mul_lt_mul_of_pos_left (cross hw hV hs hx ho) ha]

end Sections
end Tangential

