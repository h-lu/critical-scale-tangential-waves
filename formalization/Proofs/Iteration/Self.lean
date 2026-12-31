module
public import Proofs.Iteration.Pair

@[expose] public noncomputable section
namespace Tangential.Wall.Iteration.Pair
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h : ℝ} (b : Pair g h)


def load (w : b.Box) : Space g.Ω where
  toFun p := b.response p (w.val p)
  continuous_toFun := (continuous_const.mul w.val.continuous).add
    ((((restrict b.geo.smooth_q.continuousOn).continuous.pow 2).sub
      ((w.val.continuous.sub (restrict b.geo.smooth_p.continuousOn).continuous).pow 2)).div_const _)

lemma lower_load (w : b.Box) (p : closure g.Ω) (hp : p.val ∈ g.Ω) :
    -lap b.l p + b.A*b.l p ≤ b.load w p := by
  obtain ⟨m,hm,he⟩ := b.slope p (b.bounds w p) (left_mem_Icc.mpr (b.ordered p p.2))
  have h₁ : b.response p (b.l p) ≤ b.load w p :=
    sub_nonneg.mp ((mul_nonneg hm.1 (sub_nonneg.mpr (b.bounds w p).1)).trans_eq he.symm)
  apply le_trans _ h₁
  have := b.pos
  unfold response
  rw [add_comm,add_le_add_iff_left]
  rw [le_div_iff₀ (by positivity : 0 < h^3)]
  linarith only [b.lower p hp]

lemma upper_load (w : b.Box) (p : closure g.Ω) (hp : p.val ∈ g.Ω) :
    b.load w p ≤ -lap b.v p + b.A*b.v p := by
  obtain ⟨m,hm,he⟩ := b.slope p (right_mem_Icc.mpr (b.ordered p p.2)) (b.bounds w p)
  have h₁ : b.load w p ≤ b.response p (b.v p) :=
    sub_nonneg.mp ((mul_nonneg hm.1 (sub_nonneg.mpr (b.bounds w p).2)).trans_eq he.symm)
  apply le_trans h₁
  have := b.pos
  unfold response
  rw [add_comm (-(lap _ _)),add_le_add_iff_left]
  rw [div_le_iff₀ (by positivity : 0 < h^3)]
  linarith only [b.upper p hp]

def step (w : b.Box) : b.Box :=
  ⟨solve b.one b.d (b.load w),preserve_lower b.one b.d b.lo b.left _ (b.lower_load w),
    preserve_upper b.one b.d b.hi b.right _ (b.upper_load w)⟩

end Tangential.Wall.Iteration.Pair
