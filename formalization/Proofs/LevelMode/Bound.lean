module
public import Proofs.LevelAxis.Lift

/-! The physical spectrum has a uniform lower bound from the confining wall. -/
@[expose] public noncomputable section
namespace Tangential.LevelMode
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelAxis
open TubeWeak TubeSource ModeDecay ModePeak
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a B K d C L : ℝ} {R f u : Field} {v : Jet}
  {A : ℝ → Field} {H E : Steps} {U F R₀ : Solutions}

lemma form_lower (S : Wall.System g h u) (hv : HOne g.Ω v)
    (hh : ∀ x ∈ g.Ω, -C ≤ g.potential h u x) :
    -C * g.mass v ≤ g.Q h u v := by
  obtain ⟨x,hx⟩ := encode hv
  have hm := S.coeff hx.val
  have hi : Integrable (fun p => g.potential h u p * v.1 p ^ 2) (μ g.Ω) := by
    have hw := ((Lp.memLp _).ae_eq hm).integrable_mul hv.2.1
    simpa only [Pi.mul_apply,sq,mul_assoc] using! hw
  have hg : Integrable (fun p => h^2 * (v.2.1 p ^ 2 + v.2.2 p ^ 2)) (μ g.Ω) :=
    (hv.2.2.1.integrable_sq.add hv.2.2.2.integrable_sq).const_mul _
  unfold Geometry.Q Geometry.mass form sqMass
  rw [← integral_const_mul,integral_add hg hi]
  refine le_add_of_nonneg_of_le (integral_nonneg fun _ => by positivity) ?_
  apply integral_mono_ae (hv.2.1.integrable_sq.const_mul _) hi
  filter_upwards [ae_restrict_mem S.dom.opened.measurableSet] with p hp
  exact mul_le_mul_of_nonneg_right (hh p hp) (sq_nonneg _)

lemma bound (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ v, HOne g.Ω v → -C*g.mass v ≤ g.Q (H n) (U n) v := by
  obtain ⟨D,hD,hd⟩ := layer_size hB hu
  refine ⟨2*D+1,by positivity,?_⟩
  filter_upwards [hs.2,hs.1.eventually hd] with n hn ht v hv
  obtain ⟨S⟩ := system_of_smooth hg hn.1.1 (hn.1.potential_smooth hg)
  apply form_lower S hv
  intro x hx
  have hl := (abs_le.mp (contrast hn.1.1 (ht _ hn) (le_of_lt (abs_zero.trans_lt one_pos))
    x (subset_closure hx))).1
  rw [pot,sub_zero] at hl
  linarith only [hl,show 0 ≤ 2 * |g.q x| / H n from
    div_nonneg (by positivity) hn.1.1.le]

lemma change_wall (hw : Walls g h (pot g h u 0) d C) (ha : |a| ≤ K) :
    Walls g h (pot g h u a) d (C+K) := by
  have hk := (abs_nonneg _).trans ha
  constructor
  · intro x hx
    have hl := hw.lower x hx
    simp only [pot] at hl ⊢
    linarith only [hl,(abs_le.mp ha).2]
  intro p hp
  have he := hw.upper p hp
  simp only [pot,sub_zero] at he ⊢
  refine (abs_sub ..).trans (le_trans (add_le_add he ha) ?_)
  nlinarith [abs_nonneg p.2]

end Tangential.LevelMode
