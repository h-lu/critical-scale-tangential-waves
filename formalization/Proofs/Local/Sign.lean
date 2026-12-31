module
public import Proofs.Local.Kernel

/-! A crest comparison fixes the sign of the translation field.
A hypothetical sign change would produce two disjoint zero-energy
pieces missing a point of the opposite half-cylinder. -/
public noncomputable section
namespace Tangential
open Set Nodal
open scoped ContDiff
variable {c : Cells} {T : ℝ} {U W f : Field} {S D : Set Pt}

lemma LowModes.exclude (h : LowModes (some T) U f)
    (hS : Side S f) (hD : Side D f) (hs : repeats S T) (hd : repeats D T)
    (he : Disjoint S D) (hx : S.Nonempty) (hy : D.Nonempty)
    (hz : ∃ z, z ∉ S ∪ D ∧ f z ≠ 0) : False := by
  let u := part S f
  let v := part D f
  have hu : CellForm (some T) u := hS.form hs h.mode.form
  have hv : CellForm (some T) v := hD.form hd h.mode.form
  have hn (a b : ℝ) : cellQ (some T) U (a • u + b • v) ≤ 0 := by
    rw [cellQ_linear h.matched hu (hv.smul _),part_zero h.mode hu,cellQ_smul,part_zero h.mode hv,
      energy_comm,energy_smul,energy_comm,show energy (some T) U u v = 0 from disjoint he ..]
    norm_num
  obtain ⟨a,b,d,hab,_,hq⟩ := h.continuous_plane hu hv hS.continuous hD.continuous hn
  obtain ⟨z,hz,hf⟩ := hz
  have hd0 : d = 0 := by
    have hh := congrFun hq z
    simp [u,v,part,show z ∉ S from fun h => hz (.inl h),
      show z ∉ D from fun h => hz (.inr h),eq_comm,hf] at hh
    exact hh
  rw [hd0,zero_smul] at hq
  rcases hab with ha|hb
  · obtain ⟨x,hx⟩ := hx
    have hh := congrFun hq x
    simp [u,v,part,hx,disjoint_left.mp he hx,hS.interior x hx,ha] at hh
  obtain ⟨y,hy⟩ := hy
  have hh := congrFun hq y
  simp [u,v,part,hy,disjoint_left.mp he.symm hy,hD.interior y hy,hb] at hh

lemma LowModes.wave (hc : c.Lines) (hr : c.RankBounds)
    (hw : PositiveCell c.upper W) (ha : Allowed (some T) W)
    (h : LowModes (some T) (c.U W) (dy W)) (he : EvenZ W)
    (hp : W (0,T/2) < W (0,0)) : Wave c.upper W T := by
  have ht := ha.1
  have hv : Varies W := ⟨0,T/2,0,hp.ne⟩
  have hd := hw.1.1.differentiable (by decide)
  have ho := he.odd hd
  obtain ⟨y,hy,hy'⟩ := mv_step (u:=fun z => W (0,z)) (v:=fun z => dy W (0,z))
    (fun z _ => slice_y hd (0,z)) (half_pos ht)
  have hn : dy W (0,y) < 0 :=
    neg_of_mul_neg_right (hy'.symm.trans_lt (sub_neg.mpr hp)) (sub_nonneg.mpr (half_pos ht).le)
  refine ⟨hw,ht,ha.2,he,hc.strict_half hr hw ha hv ?_⟩
  intro s z hz
  by_contra! hz'
  have hm := h.mode
  have hs := hm.smooth.of_le (show (1:ℕ∞ω) ≤ 2 by decide)
  refine h.exclude (side_sector ht hm.allowed.2 hs ho one_ne_zero)
    (side_sector ht hm.allowed.2 hs ho (neg_ne_zero.mpr one_ne_zero))
    (repeats_sector ht hm.allowed.2 _) (repeats_sector ht hm.allowed.2 _)
    (disjoint_left.mpr ?_) ⟨(s,z),gate_pos ht hz,by simpa using hz'⟩
    ⟨(0,y),gate_pos ht hy,by simpa using hn⟩ ⟨(0,-y),?_,by rw [ho]; exact neg_ne_zero.mpr hn.ne⟩
  · intro x hx hy
    linarith only [hx.2,hy.2]
  have hg : gate T (-y) < 0 := by
    rw [gate,mul_neg,neg_div,Real.sin_neg,neg_lt_zero]
    exact gate_pos ht hy
  rintro (hx|hx) <;> exact hg.not_ge hx.1.le

end Tangential
