module
public import Proofs.Barrier.Residual

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

lemma normalized_bounds {d C t X E v : ℝ} (hd' : d ≤ 1) (hc : 1 ≤ C)
    (ht : 0 ≤ t) (hx : d ≤ X) (hl : t ≤ X) (hu : X ≤ t+d)
    (he : E ∈ Icc 0 (d/4)) (hv : X-(d/2+E) ≤ v) (hw : v ≤ X+(C+E)) :
    |v-t| ≤ C+2 ∧ d/8*(1+t) ≤ v ∧ v ≤ (C+2)*(1+t) := by
  have ht' := mul_le_mul_of_nonneg_right hd' ht
  have hc' := mul_le_mul_of_nonneg_right hc ht
  rw [abs_le]
  constructor
  · constructor <;> linarith only [hd',hc,he.2,hl,hu,hv,hw]
  constructor <;> linarith only [hd',ht,ht',hc',he.2,hx,hl,hu,hv,hw]

namespace Setup
variable {g : Geometry} (b : Setup g) {h : ℝ} {u : Field}

lemma point (hh : 0 < h) (x : Pt) (hx : x ∈ g.closed)
    (hu : b.lo h x ≤ u x ∧ u x ≤ b.hi h x) :
    |(u-g.m) x| ≤ (b.C+2)*h ∧
    b.d/8 * (1 + |g.q x|/h) ≤ (u x - g.p x)/h ∧
    (u x - g.p x)/h ≤ (b.C+2) * (1 + |g.q x|/h) := by
  have hr : |g.q x|/h = |g.q x/h| := by rw [abs_div,abs_of_pos hh]
  have hl : b.X h x - (b.d/2 + b.E h x) ≤ (u x - g.p x)/h := by
    rw [le_div_iff₀' hh,← b.lo_eq]
    exact sub_le_sub hu.1 le_rfl
  have hv : (u x - g.p x)/h ≤ b.X h x + (b.C + b.E h x) := by
    rw [div_le_iff₀' hh,← b.hi_eq]
    exact sub_le_sub hu.2 le_rfl
  have hw := normalized_bounds b.one b.cpos (abs_nonneg (g.q x/h))
    (le_R ..) (abs_le_R ..) (R_le b.pos _) (b.charge_mem hh hx) hl hv
  rw [← hr] at hw
  refine ⟨?_,hw.2⟩
  have hm : (u-g.m) x = u x - g.p x - |g.q x| := by simp [Geometry.m,sub_add_eq_sub_sub]
  rw [hm,← div_le_iff₀ hh,← abs_of_pos hh,← abs_div,sub_div]
  exact hw.1

end Setup

variable {g : Geometry}

theorem family (hg : g.Admissible) :
    ∃ (A : ℝ → Field) (a C : ℝ), 0 < a ∧ 0 < C ∧ Small fun h =>
      g.Solution h (A h) ∧ g.Size (A h - g.m) (C*h) ∧
      (∀ x ∈ g.closed, a*(1 + |g.q x|/h) ≤ g.Bh A h x ∧
        g.Bh A h x ≤ C*(1 + |g.q x|/h)) := by
  obtain ⟨b⟩ := setup hg
  choose! A hA using fun h (hh : h ∈ Ioo 0 b.width) => b.bounded_solution hh
  refine ⟨A,b.d/8,b.C+2,div_pos b.pos (by norm_num),by linarith [b.cpos],
    b.width,b.wpos,fun h hh => ?_⟩
  obtain ⟨hu,hs⟩ := hA h hh
  have ht := fun x hx => b.point (u:=A h) hh.1 x hx (hs x hx)
  exact ⟨hu,fun x hx => (ht x hx).1,fun x hx => (ht x hx).2⟩

end Tangential.Wall.Barrier
