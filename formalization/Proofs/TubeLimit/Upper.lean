module
public import Proofs.TubeLimit.Orientation

/-! Identification of the upper-state contribution at the moving origin using the zeroth expansion coefficient. -/
@[expose] public noncomputable section
namespace Tangential.TubeLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates SmoothLimit _root_.Tangential.Geometry

variable {g : Geometry} {c : Cells} {h a t : Steps} {y s : ℝ} {A : ℝ → Field}

lemma expansion (hp : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝[>] 0))
    (hu : g.UpperExpansion c A) (ha : Tendsto a atTop (𝓝 y)) (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => g.Bh A (h n) (g.tube (a n) (h n*t n))) atTop (𝓝 (g.B₀ c.upper y s)) := by
  obtain ⟨f,hf,hs,_,he⟩ := hu
  obtain ⟨C,hC,hb⟩ := he 0 0 0 1 one_pos
  have hz := hh.mono_right nhdsWithin_le_nhds
  have hk : Tendsto (fun n => |t n| * √(h n)) atTop (𝓝 0) := by
    simpa using ht.abs.mul hz.sqrt
  have hm : Tendsto (fun n => C*h n / exp (-1*|t n|)) atTop (𝓝 0) := by
    simpa using! (hz.const_mul C).div ((Real.continuous_exp.tendsto _).comp (ht.abs.const_mul (-1))) (exp_pos _).ne'
  have hd : Tendsto (fun n => g.Bh A (h n) (g.tube (a n) (h n*t n)) - f 0 (a n,t n))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hm
    filter_upwards [hh.eventually (small_iff.mp hb),hk.eventually (ge_mem_nhds one_pos)]
      with n hn hr
    have h1 := hn (a n) (t n) ((le_div_iff₀ (sqrt_pos.mpr (hp n))).mpr hr)
    rw [Real.norm_eq_abs,le_div_iff₀' (exp_pos _)]
    simpa only [mixed,iteratedDeriv_zero,Nat.zero_add,pow_one,Finset.range_one,
      Finset.sum_singleton,pow_zero,one_mul] using h1
  have hh' := (hs 0).1.continuous.tendsto (y,s)
  simpa only [Function.comp_def,sub_add_cancel,zero_add,hf] using hd.add
    (hh'.comp (ha.prodMk_nhds ht))

lemma Center.upper (m : Center g h a y) (hu : g.UpperExpansion c A) (p : Pt) :
    Tendsto (fun n => g.Bh A (h n) (site g h a n p)) atTop
      (𝓝 (twoThirds (g.κ y) * c.upper p.1)) := by
  have hh : Tendsto (fun n => a n + width g h a n*p.2) atTop (𝓝 y) := by
    simpa using m.center.add (m.narrow.mul_const p.2)
  have hd := third_pos (m.geo.pos y)
  have ht := (tendsto_const_nhds (x:=p.1)).div m.scale hd.ne'
  have he := expansion m.pos m.small hu hh ht
  rw [B₀,mul_div_cancel₀ _ hd.ne'] at he
  refine he.congr fun n => ?_
  simp only [site,width,Pi.div_apply]
  congr 2
  ring

end Tangential.TubeLimit

