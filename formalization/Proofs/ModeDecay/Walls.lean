module
public import Proofs.TubeSource.Nonzero

/-! Uniform lower confinement in the domain and two-sided control of the potential in the tube. -/
@[expose] public noncomputable section
namespace Tangential.ModeDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection Wall TubeSource TubeWeak
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C D B M k r δ η : ℝ} {f V u R : Field} {w : Deformation.Double}
  {A : ℝ → Field} {cell : Cells}

structure Walls (g : Geometry) (h : ℝ) (V : Field) (c C : ℝ) : Prop where
  lower : ∀ x ∈ g.Ω, c * g.distCurve x / h - C ≤ V x
  upper : ∀ p ∈ cover g h, |V (chart g h p)| ≤ C * (1 + |p.2|)

lemma contrast (hh : 0 < h) (hu : g.Size (u-g.m) (B*h)) (ha : |a| ≤ 1)
    (x : Pt) (hx : x ∈ g.closed) :
    |pot g h u a x - 2 * |g.q x| / h| ≤ 2*B+1 := by
  have ht := hu x hx
  rw [Pi.sub_apply,Geometry.m,abs_le] at ht
  have he := abs_le.mp ha
  rw [pot,Geometry.potential,abs_le]
  constructor <;> field_simp <;> nlinarith

lemma bounds (hg : g.Admissible) (hB : 0 < B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h, 0 < h → ∀ u, g.Size (u-g.m) (B*h) →
      ∀ a, |a| ≤ 1 → Walls g h (pot g h u a) c C := by
  obtain ⟨c,hc,hl⟩ := Decay.distance_lower hg
  obtain ⟨Q,hQ,hu⟩ := Blowup.q_upper hg
  let C := 2*B+1+2*Q
  refine ⟨c,C,hc,by unfold C; positivity,fun h hh u hs a ha => ⟨?_,?_⟩⟩
  · intro x hx
    have hb := (abs_le.mp (contrast hh hs ha x (subset_closure hx))).1
    have he := div_le_div_of_nonneg_right (hl x (subset_closure hx)) hh.le
    have hp := div_nonneg (abs_nonneg (g.q x)) hh.le
    unfold C
    rw [mul_div_assoc] at hb
    linarith only [hb,he,hp,hQ]
  intro p hp
  let x := chart g h p
  have hx : x ∈ g.closed := subset_closure (zone_subset hg (maps hg hp))
  have hd : g.distCurve x = h * |p.2| :=
    (distance hg hp).trans (by rw [abs_mul,abs_of_pos hh])
  have he : |g.q x| / h ≤ Q * |p.2| := by
    rw [div_le_iff₀ hh]
    refine (hu _ ⟨hx,show g.distCurve x ≤ g.r₀ from le_of_lt (show g.distCurve x < g.r₀ from maps hg hp)⟩).trans_eq ?_
    rw [hd]; ring
  have hb := abs_le.mp (contrast hh hs ha x hx)
  simp only [mul_div_assoc] at hb
  change |pot g h u a x| ≤ _
  unfold C
  rw [abs_le]
  have hv := div_nonneg (abs_nonneg (g.q x)) hh.le
  have hn := abs_nonneg p.2
  constructor <;> nlinarith

lemma layer_size (hB : 0 < B) (hu : g.Upper cell A) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, g.BoundedLayer A B h u →
      g.Size (u-g.m) (C*h) := by
  obtain ⟨_,C,_,hC,hs⟩ := hu.1
  refine ⟨C+B,add_pos hC hB,?_⟩
  filter_upwards [small_iff.mp hs] with h hh u hu x hx
  have hl := hu.2 x hx
  rw [deficit,abs_div,abs_of_pos hh.1.1,div_le_iff₀ hh.1.1,abs_sub_comm] at hl
  rw [show (u-g.m) x = (A h-g.m) x + (u x-A h x) by simp,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hh.2.2.2.1 x hx) hl)

end Tangential.ModeDecay
