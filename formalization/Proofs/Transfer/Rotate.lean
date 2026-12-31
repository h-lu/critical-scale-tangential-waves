module
public import Proofs.Transfer.Belt

/-! Pull back the entire distributional form domain along a rotation. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Galerkin Filter
variable {T : ℝ} {f g U : Field} {v : Jet} {c : Cells}

lemma shift_loc (h : LocallyIntegrableOn f univ) (a : ℝ) :
    LocallyIntegrableOn (shift f a) univ := by
  let e : Pt ≃ₜ Pt := ⟨⟨move a, move (-a),by intro x; simp [move],by intro x; simp [move]⟩,
    by unfold move; fun_prop,by unfold move; fun_prop⟩
  apply locallyIntegrableOn_univ.mpr
  change LocallyIntegrable (f ∘ e) volume
  rw [← locallyIntegrable_map_homeomorph,show Measure.map e volume = volume from
    (move_preserving a).map_eq]
  exact locallyIntegrableOn_univ.mp h

lemma WeakJet.rotate (h : WeakJet univ v) (a : ℝ) : WeakJet univ (shiftJet v a) := by
  refine ⟨shift_loc h.1 _,shift_loc h.2.1 _,shift_loc h.2.2.1 _,fun φ hφ => ?_⟩
  have hh := h.2.2.2 _ (shift_test hφ (-a))
  simp only [Measure.restrict_univ,dx_shift,dy_shift (hφ.1.differentiable (by simp))] at hh
  simp only [shiftJet,Measure.restrict_univ,shift_integral_mul]
  exact hh

lemma CellForm.rotate (h : CellForm (some T) v) (a : ℝ) :
    CellForm (some T) (shiftJet v a) := by
  obtain ⟨ht,hp,hx,hy⟩ := h.2.2
  have hm := (locallyIntegrableOn_univ.mp h.1.1).aestronglyMeasurable
  have hn := (locallyIntegrableOn_univ.mp h.1.2.1).aestronglyMeasurable
  have hk := (locallyIntegrableOn_univ.mp h.1.2.2.1).aestronglyMeasurable
  have hw : Continuous normalWeight := by unfold normalWeight; fun_prop
  have hw' : Period normalWeight T := rfl
  exact ⟨h.1.rotate a,confined_iff.mpr ⟨⟨hp.shift_l2 ht h.l2 hm a,
    hx.shift_l2 ht h.2.1.1.2.1 hn a,hy.shift_l2 ht h.2.1.1.2.2 hk a⟩,
    (hw'.mul hp).shift_l2 ht (confined_iff.mp h.2.1).2 (hw.aestronglyMeasurable.mul hm) a⟩,
    ht,hp.shift a,hx.shift a,hy.shift a⟩

lemma pair_rotate (hp : Allowed (some T) f) (hq : Period g T) (hf : L2Cell (some T) f)
    (hg : L2Cell (some T) g) (a : ℝ) :
    pair (some T) (shift f a) (shift g a) = pair (some T) f g :=
  ((hp.2.mul hq).shift_int hp.1 (hf.integrable_mul hg) a).2

lemma cubic_rotate (hp : Allowed (some T) f) (hf : L2Cell (some T) f)
    (hg : L2Cell (some T) (f*f)) (a : ℝ) : cubic T (shift f a) = cubic T f :=
  pair_rotate (hp.mul hp) hp.2 hg hf a

lemma density_period (hv : CellForm (some T) v) (hu : Period U T) :
    Period (density U v) T := by
  obtain ⟨_,hp,hx,hy⟩ := hv.2.2
  change density (shift U T) (shift v.1 T,shift v.2.1 T,shift v.2.2 T) = _
  unfold Period at hu hp hx hy
  rw [hu,hp,hx,hy]

lemma q_rotate (hv : CellForm (some T) v) (hu : Matched U) (hp : Period U T) (a : ℝ) :
    cellQ (some T) (shift U a) (shiftJet v a) = cellQ (some T) U v :=
  ((density_period hv hp).shift_int hv.2.2.1 (hv.int_density hu) a).2

lemma PositiveCell.A_eq {V : Line} (hw : PositiveCell V f) : A V f = f*f := by
  ext x
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine]
  linarith only [hw.1.2 x]

lemma PositiveCell.strong {V : Line} (hw : PositiveCell V f) (hV : IsUpper V)
    (hp : Allowed (some T) f) : Strong V T f := by
  have hh := hw.localized hV (t := some T) hp.1 2
  refine ⟨hw.1.1,hh.form hp,hh.first.first.loc.l2,hh.second.second.loc.l2,?_⟩
  rw [hw.A_eq]
  exact hw.2.1.l2_mul hw.1.1.continuous hh.loc.l2

lemma Variational.norms (h : Variational c.upper T f) (hc : c.Lines) :
    L2Cell (some T) f ∧ L2Cell (some T) (f*f) := by
  have hs := h.cell.strong hc.isUpper h.allowed
  exact ⟨hs.l2,h.cell.A_eq ▸ hs.image⟩

lemma Variational.rotate (h : Variational c.upper T f) (hc : c.Lines) (a : ℝ) :
    Variational c.upper T (shift f a) := by
  obtain ⟨hl,hl'⟩ := h.norms hc
  have he := cubic_rotate h.allowed hl hl' a
  have ha : Allowed (some T) (shift f a) := ⟨h.allowed.1,h.allowed.2.shift a⟩
  have hw := h.cell.shift a
  refine ⟨hw,ha,he.symm ▸ h.pos,fun v hv hi => ?_,fun v hv => ?_⟩
  · have hp := hv.pair.1.val
    have hm := (locallyIntegrableOn_univ.mp hv.1.1).aestronglyMeasurable
    have hg := (hp.2.mul hp.2).shift_l2 hp.1 hi (hm.mul hm) (-a)
    have hh := h.comparison _ (hv.rotate (-a)) hg
    rw [he,← cubic_rotate hp hv.l2 hi (-a),← q_rotate hv hc.1.lift (show Period
      (liftLine c.upper) T from rfl) (-a)]
    exact hh
  · have hp := hv.pair.1.val
    have hi : L2Cell (some T) (shift f a * shift f a) :=
      hw.A_eq ▸ (hw.strong hc.isUpper ha).image
    have hu : Matched (liftLine c.upper-shift f a) := (hc.matched_iff _).mpr (.inr hw)
    have hq := q_rotate hv hu (ha.sub_line c.upper).2 (-a)
    have hr := pair_rotate hp (ha.2.mul ha.2) hv.l2 hi (-a)
    have h1 : shift (liftLine c.upper-shift f a) (-a) = liftLine c.upper-f := by
      change liftLine c.upper - shift (shift f a) (-a) = _
      rw [← shift_add,neg_add_cancel,shift_zero]
    have h2 : shift (shift f a * shift f a) (-a) = f*f := by
      change shift (shift (f*f) a) (-a) = _
      rw [← shift_add,neg_add_cancel,shift_zero]
    rw [he,← hq,← hr,h1,h2]
    exact h.second _ (hv.rotate (-a))

lemma Variational.mass_le (h : Variational c.upper T f) (hc : c.Lines) :
    (∫ x in slab T, f x ^ 2) ≤ cubic T f := by
  have hs := h.cell.strong hc.isUpper h.allowed
  have hv := hs.value
  rw [h.cell.A_eq,pair_comm] at hv
  change _ ≤ pair (some T) (f*f) f
  rw [← hv]
  have hi := hc.unit_coercive hs.form
  have hj : massNorm (some T) f ^ 2 ≤ E c.upper T f :=
    (le_add_of_nonneg_right (sq_nonneg _) |>.trans (le_add_of_nonneg_right (sq_nonneg _))).trans hi
  rw [massNorm_sq,pair_self] at hj
  exact hj

end Tangential
