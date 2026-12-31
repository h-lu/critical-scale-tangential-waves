module
public import Proofs.Automatic.Mirror

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {K δ ε : ℝ} {v F : Field} {z : Pt} {t x : ℝ}

lemma edge_height (ht : t ∈ strip) (hz : z ∈ region t)
    (hb : z.1 = width ∨ |z.2| = 1) : 1+24*margin ≤ level z := by
  have hl : -(1/64) ≤ t := ht.1
  have hu : z.1 ≤ 1/64 := hz.1.2
  have hs := hz.1.1
  simp only [level,bend,margin]
  rcases hb with h|h
  · rw [h,width]
    linarith only [sq_nonneg z.2]
  rw [← sq_abs z.2,h]
  nlinarith only [hu,hs,hl]

lemma level_step (ht : t ∈ strip) (hz : z ∈ region t)
    (hx : x ∈ Icc (reflect t z).1 z.1) :
    (z.1-x)/2 ≤ level z - level (x,z.2) ∧ level z - level (x,z.2) ≤ 2*(z.1-x) := by
  have hx' := abs_le.mp (segment_in ht hz hx)
  have hz' := abs_le.mp (in_slab ht hz).1
  have hd := sub_nonneg.mpr hx.2
  have hk : 1/2 ≤ 1-(z.1+x)/16 ∧ 1-(z.1+x)/16 ≤ 2 := by constructor <;> linarith
  simp only [level,bend]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hk.1 hd,mul_le_mul_of_nonneg_right hk.2 hd]

lemma side_edge (ht : t ∈ strip) (hz : z ∈ region t) (hb : z.1 = width ∨ |z.2| = 1)
    (hs : z.1-t ≤ 4*margin) (hx : x ∈ Icc (reflect t z).1 z.1) :
    Edge (x,z.2) := by
  refine ⟨segment_in ht hz hx,(in_slab ht hz).2.1,?_⟩
  have hl := hx.1
  rw [reflect_x] at hl
  linarith only [edge_height ht hz hb,hs,hl,(level_step ht hz hx).2]

lemma reflect_lt (hx : t < z.1) : (reflect t z).1 < z.1 := by rw [reflect_x];linarith

lemma Ready.side (b : Ready K δ ε v F) (ht : t ∈ strip) (hz : z ∈ region t)
    (hb : z.1 = width ∨ |z.2| = 1) : rate K * (z.1-t) ≤ diff v t z := by
  rcases hz.1.1.eq_or_lt with hh|hh
  · rw [diff_value,mirror_eq hh.symm,hh,sub_self,sub_self,mul_zero]
  have hl := reflect_lt hh
  have hp := sub_pos.mpr hh
  rw [diff_value]
  rcases le_or_gt (z.1-t) (4*margin) with hs|hs
  · obtain ⟨x,hx,he⟩ := horizontal_mvt (b.reg.differentiable (by simp)) _ _ z.2 hl
    have hi := b.slope_bound (side_edge ht hz hb hs (Ioo_subset_Icc_self hx))
    change v z - v (reflect t z) = _ at he
    rw [reflect_x] at he
    linarith only [he,mul_le_mul_of_nonneg_right hi hp.le,mul_pos (rate_pos b.pos) hp]
  have hh := in_slab ht hz
  have hz' : Edge z := ⟨hh.1,hh.2.1,by linarith only [edge_height ht hz hb,margin_pos]⟩
  have hv := b.value hz'
  have hw := b.lower _ (inner_sub (reflected_in ht hz))
  have hk : (z.1-(reflect t z).1)/2 ≤ level z - level (reflect t z) :=
    (level_step ht hz (left_mem_Icc.mpr hl.le)).1
  nth_rw 1 [reflect_x] at hk
  linarith only [hv,hw,hk,b.tight,hs,mul_le_mul_of_nonneg_right (rate_le b.kp) hp.le,margin_pos]

end Tangential.Wall.Automatic
