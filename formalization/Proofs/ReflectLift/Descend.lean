module
public import Proofs.ReflectLift.Inverse

/-! Descent of periodic fields supported on a closed substrip inside the tube. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection Wall Deformation

variable {g : Geometry} {h : ℝ} {p q x : Pt} {F : Field}

open Classical in
def extend (g : Geometry) (h : ℝ) (F : Field) (x : Pt) : ℝ :=
  if hx : ∃ p ∈ cover g h, chart g h p = x then F hx.choose else 0

structure Tab (h : ℝ) (g : Geometry) (F : Field) : Prop where
  periodic : ∀ s, Function.Periodic (fun y => F (y,s)) g.ell
  zero : ∀ p : Pt, p.2 ∉ band h → F p = 0

variable (b : Tube g h)
include b

lemma coordinates (hx : x ∈ zone g) : ∃ p ∈ cover g h, chart g h p = x := by
  rw [← b.image] at hx
  obtain ⟨p,hp,he⟩ := hx
  exact ⟨p,panel_subset hp,he⟩

lemma off_tube (hx : x ∉ zone g) : extend g h F x = 0 := by
  rw [extend,dite_eq_right]
  rintro ⟨p,hp,rfl⟩
  exact hx (maps b.geo hp)

variable (hf : Tab h g F)
include hf

lemma tab_eq (hp : p ∈ cover g h) (hq : q ∈ cover g h)
    (he : chart g h p = chart g h q) : F p = F q := by
  obtain ⟨⟨m,hm⟩,hs⟩ := b.unique hp hq he
  change F (p.1,p.2) = F (q.1,q.2)
  rw [hs,show p.1 = q.1+m*g.ell by linarith]
  exact (hf.periodic _).int_mul m _

lemma on_tube (hp : p ∈ cover g h) : extend g h F (chart g h p) = F p := by
  have ht := coordinates b (maps b.geo hp)
  rw [extend,dite_eq_left ht]
  exact tab_eq b hf ht.choose_spec.1 hp ht.choose_spec.2

lemma support (hs : 2*√h < g.r₀) : tsupport (extend g h F) ⊆ zone g := by
  have hc : IsClosed {x | g.distCurve x ≤ 2*√h} :=
    isClosed_le (Wall.Decay.distance_cont b.geo) continuous_const
  refine Subset.trans (closure_minimal ?_ hc) (fun x hx => lt_of_le_of_lt hx hs)
  intro x hx
  have ht : x ∈ zone g := by
    by_contra hn
    exact hx (off_tube b hn)
  obtain ⟨p,hp,rfl⟩ := coordinates b ht
  have hm : p.2 ∈ band h := by
    by_contra hn
    exact hx ((on_tube b hf hp).trans (hf.zero _ hn))
  exact (distance b.geo hp).trans_le (band_bound b.pos hm)

lemma smooth {n : ℕ∞} (hs : 2*√h < g.r₀) (hd : ContDiff ℝ n F) :
    ContDiff ℝ n (extend g h F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ zone g
  · obtain ⟨p,hp,rfl⟩ := coordinates b hx
    apply descend b hp
    apply hd.contDiffAt.congr_of_eventuallyEq
    filter_upwards [cover_open.mem_nhds hp] with q hq
    exact on_tube b hf hq
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport (extend g h F)).isOpen_compl.mem_nhds
    (mt (@support _ _ _ b hf hs x) hx)] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

lemma test (hs : 2*√h < g.r₀) (hd : ContDiff ℝ ∞ F) : testOn g.Ω (extend g h F) := by
  have ht := (support b hf hs).trans (zone_subset b.geo)
  exact ⟨smooth b hf hs hd,HasCompactSupport.of_support_subset_isCompact b.geo.compact
    ((subset_tsupport _).trans (ht.trans subset_closure)),ht⟩

end Tangential.ReflectLift
