module
public import Proofs.Decay.Comparison

@[expose] public noncomputable section
namespace Tangential.Wall.Decay
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Tangential.Geometry
variable {g : Geometry} {A : ℝ → Field} {h a B C : ℝ} {u : Field}

lemma difference (s : Selected g A h a C) (hu : g.BoundedLayer A B h u) :
    g.Size (u-g.m) ((C+B)*h) := by
  intro x hx
  have hp := hu.2 x hx
  rw [deficit,abs_div,abs_of_pos s.hp,div_le_iff₀ s.hp,abs_sub_comm] at hp
  have he : (u-g.m) x = (A h-g.m) x + (u x-A h x) := by simp only [Pi.sub_apply];ring
  rw [he,add_mul]
  exact (abs_add_le ..).trans (add_le_add (s.size x hx) hp)

lemma exterior_bound (hg : g.Admissible) (hC : 0 < C) :
    Small fun h => ∀ u, g.Size (u-g.m) (C*h) → ∀ x ∈ g.closed,
      g.r₀ ≤ g.distCurve x → |u x - g.m x| ≤ |g.q x|/2 := by
  obtain ⟨d,hd,hb⟩ := exterior hg hg.tubular.1
  refine ⟨(d/2)/C,div_pos (half_pos hd) hC,fun h hh u hu x hx hr => ?_⟩
  exact (hu x hx).trans (((le_div_iff₀' hC).mp hh.2.le).trans
    (div_le_div_of_nonneg_right (hb x hx hr) (by norm_num)))

lemma max_deficit (s : Positive g A h a) (hu : g.Solution h u) :
    ∃ x ∈ g.closed, deficit A h u x = g.supNorm (deficit A h u) ∧
      ∀ y ∈ g.closed, deficit A h u y ≤ deficit A h u x := by
  obtain ⟨x,hx,hm⟩ := s.geo.compact.exists_isMaxOn
    s.geo.connected.nonempty.closure (s.deficit_cont hu)
  have he : IsGreatest ((fun y => |deficit A h u y|) '' g.closed) (deficit A h u x) := by
    refine ⟨⟨x,hx,abs_of_nonneg (s.nonneg hu x hx)⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (abs_of_nonneg (s.nonneg hu y hy)).trans_le (hm hy)
  exact ⟨x,hx,he.csSup_eq.symm,fun y hy => hm hy⟩

lemma maximum_location (s : Selected g A h a C) (hu : g.BoundedLayer A B h u)
    (hne : ¬g.equal u (A h)) {x : Pt} (_hx : x ∈ g.closed)
    (hm : ∀ y ∈ g.closed, deficit A h u y ≤ deficit A h u x)
    {c D : ℝ} (hc : 0 < c)
    (ht : deficit A h u x ≤ D * Real.exp (-c*g.distCurve x/h)) :
    g.distCurve x ≤ D/(a*c)*h := by
  obtain ⟨y,hy,he,_⟩ := max_deficit s.toPositive hu.1
  have hs := ((s.away hu.1 hne).trans_eq he.symm).trans ((hm y hy).trans ht)
  rw [neg_mul,neg_div,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hs
  have hr := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (c*g.distCurve x/h)) s.pos.le
  rw [← div_le_iff₀ s.hp,le_div_iff₀ (mul_pos s.pos hc)]
  rw [mul_div_assoc] at hr hs
  linarith only [hs,hr,s.pos]

end Tangential.Wall.Decay
