module
public import Proofs.EvenGap.Half

/-! Dominated convergence on expanding half-periods for the mass and the original quadratic form. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology


abbrev H := halfRegion none

lemma open_H : IsOpen H := isOpen_lt continuous_const continuous_snd
lemma sub_H (l) : slab l ⊆ H := fun _ hp => hp.1

lemma restrict_test {U S : Set Pt} {v : Jet} (hU : IsOpen U) (hS : IsOpen S) (hs : S ⊆ U)
    (h : StripTest U v) : StripTest S v := by
  have h' := (Wall.weak_iff hU).mp h.1
  have hm := Measure.restrict_mono hs (le_refl volume)
  exact ⟨(Wall.weak_iff hS).mpr ⟨h'.1.mono hs,h'.2.mono hs⟩,
    ⟨h.2.1.1.mono_measure hm,h.2.1.2.1.mono_measure hm,h.2.1.2.2.mono_measure hm⟩,
    h.2.2.mono_set hs⟩

variable {c : Cells} {l : ℕ → ℝ} {W F : ℕ → Field} {f g : Field} {v : Jet}

lemma expanding (hl : Tendsto l atTop atTop)
    (hm : ∀ n, AEStronglyMeasurable (F n) (volume.restrict H))
    (hi : IntegrableOn g H)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ slab (l n), |F n x| ≤ g x)
    (hf : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x in slab (l n), F n x) atTop (𝓝 (∫ x in H, f x)) := by
  let G (n) := (slab (l n)).indicator (F n)
  have he (n) : (∫ x in H, G n x) = ∫ x in slab (l n), F n x := by
    rw [show G n = _ from rfl,integral_indicator (Ends.slab_o _).measurableSet,
      Measure.restrict_restrict (Ends.slab_o _).measurableSet,inter_eq_left.mpr (sub_H _)]
  simp_rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x|)
    (Eventually.of_forall fun n => (hm n).indicator (Ends.slab_o _).measurableSet) ?_ hi.abs ?_
  · filter_upwards [hb] with n hn
    filter_upwards with x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ slab (l n)
    · unfold G
      rw [indicator_of_mem hx]
      exact (hn x hx).trans (le_abs_self _)
    simp [G,hx]
  filter_upwards [ae_restrict_mem open_H.measurableSet] with x hx
  apply (hf x).congr'
  filter_upwards [hl.eventually (eventually_gt_atTop x.2)] with n hn
  exact (indicator_of_mem (show x ∈ slab (l n) from ⟨hx,hn⟩) _).symm

lemma mass_limit (hl : Tendsto l atTop atTop) (h : StripTest H v) :
    Tendsto (fun n => sqMass (slab (l n)) v.1) atTop (𝓝 (sqMass H v.1)) :=
  expanding hl (fun _ => h.2.1.integrable_mass.aestronglyMeasurable) h.2.1.integrable_mass
    (Eventually.of_forall fun _ x _ => (abs_of_nonneg (sq_nonneg (v.1 x))).le)
    (fun _ => tendsto_const_nhds)

lemma cost_limit (hc : c.Lines) (hl : Tendsto l atTop atTop) (h : StripTest H v)
    (hw : ∀ n, PositiveCell c.upper (W n)) (hf : Tendsto W atTop (𝓝 f)) :
    Tendsto (fun n => Q (slab (l n)) (c.U (W n)) v) atTop (𝓝 (Q H (c.U f) v)) := by
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  have hi := h.2.int_density hc.1.lift
  have hj := h.2.1.integrable_mass.const_mul (2*B)
  have hm (n) := h.2.int_density ((hc.matched_iff _).mpr (Or.inr (hw n)))
  refine expanding (F:=fun n => density (c.U (W n)) v) (f:=density (c.U f) v)
    hl (fun n => (hm n).aestronglyMeasurable) (hi.abs.add hj) ?_ ?_
  · refine Eventually.of_forall fun n x _ => ?_
    have hh : density (c.U (W n)) v x = density (liftLine c.upper) v x -
        2 * W n x * v.1 x ^ 2 := by simp only [density,Cells.U,Pi.sub_apply]; ring
    rw [hh]
    apply (abs_sub ..).trans
    refine add_le_add le_rfl ?_
    rw [abs_mul,abs_mul,abs_of_pos zero_lt_two,abs_of_nonneg (sq_nonneg (v.1 x))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (((hw n).2.1.le_sup x).trans (hb _ (hw n))) zero_le_two) (sq_nonneg _)
  intro x
  have ht := tendsto_pi_nhds.mp hf x
  simp only [density,Cells.U,Pi.sub_apply]
  exact tendsto_const_nhds.add
    ((tendsto_const_nhds.mul (tendsto_const_nhds.sub ht)).mul_const _)

end Tangential.EvenGap

