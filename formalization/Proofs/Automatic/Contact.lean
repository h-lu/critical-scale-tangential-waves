module
public import Proofs.Automatic.Strict

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {K δ ε : ℝ} {v F : Field} {z : Pt} {t : ℝ}

lemma plane_contact (b : Ready K δ ε v F) (ht : t ∈ strip)
    (hw : Works v t) (hy : |z.2| ≤ 1) (hx : z.1 = t) : dx v z < 0 := by
  rcases ht.2.eq_or_lt with h|h
  · have hz : z ∈ region t := ⟨⟨hx.ge,hx.le.trans h.le⟩,abs_le.mp hy⟩
    have hi := in_slab ht hz
    have he : Edge z := ⟨hi.1,hy,by
      linarith only [edge_height ht hz (Or.inl (hx.trans h)),margin_pos]⟩
    exact (b.slope_bound he).trans_lt (neg_neg_of_pos (rate_pos b.pos))
  by_contra! hn
  have hc : Continuous (fun s => dx v (s,z.2)) :=
    (dx_smooth b.reg).continuous.comp (continuous_id.prodMk continuous_const)
  have hd : -(rate K)/2 < dx v (t,z.2) := by
    rw [← hx,Prod.eta]
    linarith only [hn,rate_pos b.pos]
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (show {x | -(rate K)/2 < dx v (x,z.2)} ∈ 𝓝 t from
    hc.continuousAt (lt_mem_nhds hd))
  obtain ⟨x,hx',hx''⟩ := exists_between (lt_min h (lt_add_of_pos_right t hr))
  have h₁ := (lt_min_iff.mp hx'').1
  have h₂ := (lt_min_iff.mp hx'').2
  let p : Pt := (x,z.2)
  have hp : p ∈ region t := ⟨⟨hx'.le,h₁.le⟩,abs_le.mp hy⟩
  have hs := b.strict ht hw p hp
  obtain ⟨a,ha,he⟩ := horizontal_mvt (b.reg.differentiable (by simp)) (2*t-x) x z.2
    (by linarith)
  have ha' : -(rate K)/2 < dx v (a,z.2) := hh (by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [ha.1,ha.2,h₂])
  change rate K*(x-t) ≤ v (-1*x+2*t,z.2) - v (x,z.2) at hs
  rw [show -1*x+2*t = 2*t-x by ring] at hs
  linarith only [he,hs,mul_lt_mul_of_pos_right ha' (sub_pos.mpr hx')]

lemma bad_point (hv : ContDiff ℝ ∞ v) (hz : z ∈ region t) (hh : diff v t z < 0) :
    ∃ c ∈ Ioo (reflect t z).1 z.1, 0 < dx v (c,z.2) := by
  have ht := hz.1.1.lt_of_ne (fun he => by
    rw [diff_value,mirror_eq he.symm,sub_self] at hh
    exact lt_irrefl _ hh)
  have hi := reflect_lt ht
  obtain ⟨c,hc,he⟩ := horizontal_mvt (hv.differentiable (by simp)) _ _ z.2 hi
  change v z - v (reflect t z) = _ at he
  refine ⟨c,hc,pos_of_mul_pos_left ?_ (sub_pos.mpr hi).le⟩
  rw [← he]
  exact sub_pos.mpr (sub_neg.mp hh)

end Tangential.Wall.Automatic
