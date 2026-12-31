module
public import Proofs.Barrier.Setup

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Setup
variable {g : Geometry} (b : Setup g) (h : ℝ) {x : Pt}

def core : Field := g.p + round b.d h ∘ g.q
def film : Field := edge b.d b.K h ∘ b.f
def lo : Field := (b.core h + fun _ => -(h*b.d/2)) - b.film h
def hi : Field := (b.core h + fun _ => h*b.C) + b.film h
def X (x : Pt) := R b.d (g.q x/h)
def E (x : Pt) := charge b.d b.K h (b.f x)

lemma smooth_core : ContDiffOn ℝ ∞ (b.core h) g.closed :=
  b.geo.smooth_p.add ((round_smooth b.pos h).comp_contDiffOn b.geo.smooth_q)

lemma smooth_film : ContDiff ℝ ∞ (b.film h) :=
  (edge_smooth _ _ _).comp b.sign.smooth

lemma smooth_lo : ContDiffOn ℝ ∞ (b.lo h) g.closed :=
  ((b.smooth_core h).add contDiffOn_const).sub (b.smooth_film h).contDiffOn

lemma smooth_hi : ContDiffOn ℝ ∞ (b.hi h) g.closed :=
  ((b.smooth_core h).add contDiffOn_const).add (b.smooth_film h).contDiffOn

lemma lo_eq (x : Pt) :
    b.lo h x - g.p x = h*(b.X h x - (b.d/2 + b.E h x)) := by
  simp only [lo,core,film,Pi.sub_apply,Pi.add_apply,Function.comp_apply,round,edge,E,X,charge]
  ring

lemma hi_eq (x : Pt) :
    b.hi h x - g.p x = h*(b.X h x + (b.C + b.E h x)) := by
  simp only [hi,core,film,Pi.add_apply,Function.comp_apply,round,edge,E,X,charge]
  ring

variable {h}
lemma charge_mem (hh : 0 < h) (hx : x ∈ g.closed) : b.E h x ∈ Icc 0 (b.d/4) :=
  charge_range b.pos b.kpos hh (b.sign.cl _ hx)

lemma ordered (hh : 0 < h) (x : Pt) (hx : x ∈ g.closed) : b.lo h x ≤ b.hi h x := by
  apply (sub_le_sub_iff_right (g.p x)).mp
  rw [b.lo_eq,b.hi_eq]
  apply mul_le_mul_of_nonneg_left _ hh.le
  linarith only [b.cpos,b.pos,(b.charge_mem hh hx).1]

lemma gap (hh : 0 < h) (x : Pt) (hx : x ∈ g.closed) : h*(b.d/4) ≤ b.lo h x - g.p x := by
  rw [b.lo_eq]
  apply mul_le_mul_of_nonneg_left _ hh.le
  linarith only [(b.charge_mem hh hx).2,show b.d ≤ b.X h x from le_R ..]

end Setup

end Tangential.Wall.Barrier
