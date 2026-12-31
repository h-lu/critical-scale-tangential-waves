module
public import Proofs.ReflectLevel.Local

/-! Local lower and upper bounds for the infimum of strict thresholds. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall Deformation

variable {g : Geometry} {h η θ a c d K : ℝ} {u R : Field} {w : Double} {n : ℕ}

namespace Family
variable (b : Family g h u R)
include b

lemma enters (hη : η ∈ Icc (0:ℝ) 1) (ha : g.reflectedLevel h u R η (n+1) < a) :
    a ∈ cuts g h u R n η := by
  obtain ⟨v,hv,hva⟩ := exists_lt_of_csInf_lt (b.nonempty n hη) ha
  exact up hv hva.le

lemma lower (hη : η ∈ Icc (0:ℝ) 1) (ha : a < g.reflectedLevel h u R η (n+1)) :
    ∀ᶠ θ in 𝓝[Icc (0:ℝ) 1] η, a < g.reflectedLevel h u R θ (n+1) := by
  obtain ⟨x,hax,hx⟩ := exists_between ha
  obtain ⟨y,hxy,hy⟩ := exists_between hx
  obtain ⟨z,hxz,hzy⟩ := exists_between (add_lt_add_left hxy b.shift)
  have ht : ∀ᶠ θ in 𝓝[Icc (0:ℝ) 1] η, Compare b.ratio (x+b.shift) z (y+b.shift) θ η :=
    local_compare hη b.ratio_pos hxz hzy continuousWithinAt_id.tendsto
      tendsto_const_nhds self_mem_nhdsWithin (fun he => Eventually.of_forall fun _ => he)
  filter_upwards [ht,self_mem_nhdsWithin] with θ he hθ
  refine hax.trans_le (le_of_not_gt fun hc => ?_)
  have hx' := b.enters (n:=n) hθ hc
  exact hy.not_ge (csInf_le (b.bounded hη) (b.compare hθ he hx'))

lemma upper_interior (hη : η ∈ Icc (0:ℝ) 1) (hn : η ≠ 1)
    (ha : g.reflectedLevel h u R η (n+1) < a) :
    ∀ᶠ θ in 𝓝[Icc (0:ℝ) 1] η, g.reflectedLevel h u R θ (n+1) < a := by
  obtain ⟨x,hx,hxa⟩ := exists_between ha
  obtain ⟨y,hxy,hya⟩ := exists_between hxa
  obtain ⟨z,hxz,hzy⟩ := exists_between (add_lt_add_left hxy b.shift)
  have ht : ∀ᶠ θ in 𝓝[Icc (0:ℝ) 1] η, Compare b.ratio (x+b.shift) z (y+b.shift) η θ :=
    local_compare hη b.ratio_pos hxz hzy tendsto_const_nhds
      continuousWithinAt_id.tendsto (Eventually.of_forall fun _ => hη)
        (fun he => (hn he).elim)
  filter_upwards [ht,self_mem_nhdsWithin] with θ he hθ
  exact lt_of_le_of_lt (csInf_le (b.bounded hθ) (b.compare hη he (b.enters hη hx))) hya

lemma upper_edge (ha : g.reflectedLevel h u R 1 (n+1) < a) :
    ∀ᶠ θ in 𝓝[Icc (0:ℝ) 1] 1, g.reflectedLevel h u R θ (n+1) < a := by
  rw [b.endpoint,b.r.level] at ha
  obtain ⟨x,hx,hxa⟩ := exists_between ha
  obtain ⟨t⟩ := b.trial n
  have hl : Tendsto (fun θ => b.r.l n + (1-θ)*t.size) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 (b.r.l n)) := by
    have hc : Continuous (fun θ : ℝ => b.r.l n + (1-θ)*t.size) := by fun_prop
    simpa using hc.continuousWithinAt (x:=1) (s:=Icc 0 1) |>.tendsto
  filter_upwards [hl.eventually (gt_mem_nhds hx),self_mem_nhdsWithin] with θ he hθ
  exact lt_of_le_of_lt (csInf_le (b.bounded hθ) (t.upper hθ he)) hxa

lemma continuous (n : ℕ) :
    ContinuousOn (fun η => g.reflectedLevel h u R η (n+1)) (Icc 0 1) := by
  intro η hη
  refine tendsto_order.mpr ⟨fun a ha => b.lower hη ha,fun a ha => ?_⟩
  by_cases he : η = 1
  · subst η
    exact b.upper_edge ha
  exact b.upper_interior hη he ha

end Family

end Tangential.ReflectLevel
