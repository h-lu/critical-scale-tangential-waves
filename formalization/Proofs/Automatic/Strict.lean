module
public import Proofs.Automatic.Sides

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {K δ ε : ℝ} {v F : Field} {z : Pt} {t : ℝ}

lemma mirror_mvt (hf : Differentiable ℝ F) (ht : t ∈ strip)
    (hz : z ∈ region t) (hx : t < z.1) :
    ∃ p ∈ box, F z - F (reflect t z) = dx F p * (2*(z.1-t)) := by
  obtain ⟨x,hx',he⟩ := horizontal_mvt hf _ _ z.2 (reflect_lt hx)
  refine ⟨(x,z.2),inner_sub (slab_in (segment_in ht hz (Ioo_subset_Icc_self hx'))
    (in_slab ht hz).2.1),?_⟩
  change F z - F (reflect t z) = _ at he
  rw [reflect_x] at he
  linarith only [he]

lemma Cap.reflected (b : Cap K δ ε v F) (ht : t ∈ strip)
    (hz : z ∈ region t) (hx : t < z.1) :
    (z.1-t)/2 ≤ -(ε^2)*lap (Automatic.diff v t) z -
      weight z*(v (reflect t z)+v z)*Automatic.diff v t z := by
  have hp := sub_pos.mpr hx
  obtain ⟨p,hp',he⟩ := mirror_mvt (b.smooth.differentiable (by simp)) ht hz hx
  obtain ⟨q,hq,hi⟩ := mirror_mvt (weight_reg.differentiable (by simp)) ht hz hx
  have hh : weight z ≤ weight (reflect t z) := sub_nonpos.mp (hi.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (weight_slope hq).2 (by positivity)))
  rw [diff_lap b.reg,diff_value]
  linarith only [he,mul_le_mul_of_nonneg_right (b.slope _ hp') hp.le,
    mul_le_mul_of_nonneg_right hh (sq_nonneg (v (reflect t z))),
    b.pde _ (inner_sub (reflected_in ht hz)),b.pde _ (inner_sub (region_in ht hz))]

def plane (t k : ℝ) : Field := fun z => k*(z.1-t)
lemma plane_reg (t k) : ContDiff ℝ ∞ (plane t k) := by unfold plane;fun_prop
lemma plane_lap (t k z) : lap (plane t k) z = 0 := by
  have hx : dx (plane t k) = fun _ => k := by
    funext x
    exact (((hasDerivAt_id' x.1).sub_const t).const_mul k).deriv.trans (mul_one _)
  have hy : dy (plane t k) = 0 := funext fun x => (hasDerivAt_const x.2 (k*(x.1-t))).deriv
  simp [lap,hx,hy,dx]

def Works (v : Field) (t : ℝ) := ∀ z ∈ region t, 0 ≤ Automatic.diff v t z

lemma Ready.strict (b : Ready K δ ε v F) (ht : t ∈ strip) (hw : Works v t) :
    ∀ z ∈ region t, rate K * (z.1-t) ≤ Automatic.diff v t z := by
  let f := plane t (rate K) - Automatic.diff v t
  have hf : ContDiff ℝ ∞ f := (plane_reg _ _).sub (diff_reg b.reg _)
  intro y hy
  obtain ⟨x,hx,he⟩ := (region_compact t).exists_isMaxOn ⟨y,hy⟩ hf.continuous.continuousOn
  suffices h : f x ≤ 0 from sub_nonpos.mp ((he hy).trans h)
  by_contra! h
  have hh : Automatic.diff v t x < rate K * (x.1-t) := sub_pos.mp h
  have hn : ¬(x.1 = width ∨ |x.2| = 1) := fun h' => hh.not_ge (b.side ht hx h')
  have h₁ := hx.1.2.lt_of_ne (not_or.mp hn).1
  have h₂ := (abs_le.mpr hx.2).lt_of_ne (not_or.mp hn).2
  have h₃ : t < x.1 := lt_of_sub_pos
    (pos_of_mul_pos_right ((hw x hx).trans_lt hh) (rate_pos b.pos).le)
  have hl : lap (Automatic.diff v t) x ≥ 0 := by
    have hu := lap_nonpos hf.continuous.continuousAt (he.isLocalMax (region_nhds h₃ h₁ h₂))
    rw [show f = plane t (rate K) - Automatic.diff v t from rfl,lap_sub (c2 (plane_reg _ _)).contDiffAt
      (c2 (diff_reg b.reg _)).contDiffAt,plane_lap] at hu
    linarith only [hu]
  have hxi := inner_sub (region_in ht hx)
  have hxr := inner_sub (reflected_in ht hx)
  have h₄ : -(v (reflect t x)+v x) ≤ 2*K := by
    linarith only [(abs_le.mp (b.bound _ hxi)).1,(abs_le.mp (b.bound _ hxr)).1]
  have h₅ : -(weight x*(v (reflect t x)+v x)) ≤ 4*K := by
    linarith only [mul_le_mul_of_nonneg_left h₄ (by linarith [(weight_bound hxi).1] : 0 ≤ weight x),
      mul_le_mul_of_nonneg_right (weight_bound hxi).2 b.pos.le]
  have h₆ := mul_le_mul_of_nonneg_right h₅ (hw x hx)
  linarith only [b.reflected ht hx h₃,h₆,mul_lt_mul_of_pos_left hh b.pos,
    congrArg (fun a => a*(x.1-t)) (rate_eq b.pos),h₃,
    mul_nonneg (sq_nonneg ε) hl]

end Tangential.Wall.Automatic
