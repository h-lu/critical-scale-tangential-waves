module
public import Proofs.Automatic.Ready

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def width : ℝ := 1/64
def strip := Icc (-width) width
def region (t : ℝ) : Set Pt := Icc t width ×ˢ Icc (-1) 1
def reflect (t : ℝ) (z : Pt) : Pt := (-1*z.1+2*t,z.2)
def diff (v : Field) (t : ℝ) : Field := affineX v (-1) (2*t) - v

lemma width_pos : 0 < width := by norm_num [width]
lemma region_compact (t : ℝ) : IsCompact (region t) := isCompact_Icc.prod isCompact_Icc
lemma region_closed (t : ℝ) : IsClosed (region t) := (region_compact t).isClosed
lemma reflect_cont : Continuous (fun p : ℝ × Pt => reflect p.1 p.2) := by unfold reflect;fun_prop
lemma reflect_x (t : ℝ) (z : Pt) : (reflect t z).1 = 2*t-z.1 := by simp [reflect,sub_eq_neg_add]
lemma reflect_y (t : ℝ) (z : Pt) : (reflect t z).2 = z.2 := rfl
lemma diff_value (v : Field) (t : ℝ) (z : Pt) : diff v t z = v (reflect t z)-v z := rfl
lemma diff_reg {v : Field} (h : ContDiff ℝ ∞ v) (t) : ContDiff ℝ ∞ (diff v t) :=
  (smooth_affineX h _ _).sub h
lemma diff_cont {v : Field} (h : ContDiff ℝ ∞ v) :
    Continuous (fun p : ℝ × Pt => diff v p.1 p.2) :=
  (h.continuous.comp reflect_cont).sub (h.continuous.comp continuous_snd)
lemma diff_lap {v : Field} (h : ContDiff ℝ ∞ v) (t z) :
    lap (diff v t) z = lap v (reflect t z) - lap v z := by
  rw [diff,lap_sub (c2 (smooth_affineX h _ _)).contDiffAt (c2 h).contDiffAt,
    lap_affineX (c2 h) (by norm_num : (-1:ℝ)^2 = 1)]
  rfl

variable {z : Pt} {t x y : ℝ} {v : Field}

lemma slab_in (hx : |x| ≤ 1/16) (hy : |y| ≤ 1) : (x,y) ∈ innerBox := by
  exact ⟨⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩,
    by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩

lemma in_slab (ht : t ∈ strip) (hz : z ∈ region t) :
    |z.1| ≤ 1/16 ∧ |z.2| ≤ 1 ∧ |(reflect t z).1| ≤ 1/16 := by
  have hl : -(1/64) ≤ t := ht.1
  have hu : z.1 ≤ 1/64 := hz.1.2
  have hs : t ≤ z.1 := hz.1.1
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr hz.2,?_⟩
  rw [reflect_x,abs_le]
  constructor <;> linarith

lemma region_in (ht : t ∈ strip) (hz : z ∈ region t) : z ∈ innerBox := by
  have hh := in_slab ht hz
  exact slab_in hh.1 hh.2.1

lemma reflected_in (ht : t ∈ strip) (hz : z ∈ region t) : reflect t z ∈ innerBox := by
  have hh := in_slab ht hz
  exact slab_in hh.2.2 hh.2.1

lemma segment_in (ht : t ∈ strip) (hz : z ∈ region t)
    (hx : x ∈ Icc (reflect t z).1 z.1) : |x| ≤ 1/16 := by
  have hh := in_slab ht hz
  exact abs_le.mpr ⟨(abs_le.mp hh.2.2).1.trans hx.1,hx.2.trans (abs_le.mp hh.1).2⟩

lemma mirror_eq (h : z.1 = t) : reflect t z = z := by
  ext
  · rw [reflect_x,h];ring
  exact rfl

lemma region_nhds (hx : t < z.1) (hu : z.1 < width) (hy : |z.2| < 1) :
    region t ∈ 𝓝 z := prod_mem_nhds (Icc_mem_nhds hx hu)
      (Icc_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2)

lemma horizontal_mvt (hf : Differentiable ℝ v) (a b y : ℝ) (hab : a < b) :
    ∃ c ∈ Ioo a b, v (b,y)-v (a,y) = dx v (c,y)*(b-a) := by
  have h (t) : HasDerivAt (fun s => v (s,y)) (dx v (t,y)) t := slice_x hf (t,y)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ (fun t => dx v (t,y)) hab
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => h t)
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

end Tangential.Wall.Automatic
