module
public import Proofs.Barrier.Fields

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Setup
open Iteration
variable {g : Geometry} (b : Setup g) {h : ℝ} {x : Pt}

lemma wall_lt (hh : 0 < h) (hx : x ∈ frontier g.Ω) :
    |Out g.Ω (b.core h) x b.f| < Out g.Ω (b.film h) x b.f := by
  have hd := domain b.geo
  have hq := b.geo.smooth_q.differentiableOn (by simp) x hx.1
  have hp := b.geo.smooth_p.differentiableOn (by simp) x hx.1
  have hf := b.sign.smooth.differentiable (by simp) x
  have hr := ((round_smooth b.pos h).comp_contDiffOn b.geo.smooth_q).differentiableOn (by simp) x hx.1
  have hs : Out g.Ω (b.core h) x b.f =
      Out g.Ω g.p x b.f + Out g.Ω (round b.d h ∘ g.q) x b.f := by
    unfold Out core Geometry.closed at *
    rw [(hp.hasFDerivWithinAt.add hr.hasFDerivWithinAt).fderivWithin (hd.unique _ hx.1)]
    rfl
  rw [hs,film,out_comp hd hx.1 hq (round_der b.pos hh),
    out_comp hd hx.1 hf.differentiableWithinAt (edge_der hh b.d b.K),
    (b.defines _ hx).1,charge_zero]
  refine lt_of_le_of_lt ((abs_add_le ..).trans (add_le_add le_rfl ?_)) (b.wall _ hx)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (slope_le b.pos _)

lemma left (hh : 0 < h) : Lower g.Ω (b.lo h) := by
  intro x hx
  refine ⟨b.f,b.defines _ hx,?_⟩
  have hd := ((b.smooth_core h).differentiableOn (by simp) x hx.1).hasFDerivWithinAt
  have hf := ((b.smooth_film h).differentiable (by simp) x).differentiableWithinAt
    (s:=closure g.Ω)
  have he := ((hd.add_const (-(h*b.d/2))).sub hf.hasFDerivWithinAt).fderivWithin
    ((domain b.geo).unique _ hx.1)
  unfold Out lo
  erw [he]
  exact sub_neg.mpr ((le_abs_self _).trans_lt (b.wall_lt hh hx))

lemma right (hh : 0 < h) : Upper g.Ω (b.hi h) := by
  intro x hx
  refine ⟨b.f,b.defines _ hx,?_⟩
  have hd := ((b.smooth_core h).differentiableOn (by simp) x hx.1).hasFDerivWithinAt
  have hf := ((b.smooth_film h).differentiable (by simp) x).differentiableWithinAt
    (s:=closure g.Ω)
  have he := ((hd.add_const (h*b.C)).add hf.hasFDerivWithinAt).fderivWithin
    ((domain b.geo).unique _ hx.1)
  unfold Out hi
  erw [he]
  exact neg_lt_iff_pos_add'.mp ((neg_le_abs _).trans_lt (b.wall_lt hh hx))

end Setup

end Tangential.Wall.Barrier
