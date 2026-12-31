module
public import Proofs.Repeat.Weak

/-! The translation field has energy zero and is visible to the
first block constraint. Remove that constraint by subtracting a
multiple of the translation from each test. -/
public noncomputable section
namespace Tangential.Repeat
open Set MeasureTheory
variable {T L : ℝ} {U W ψ : Field} {c : Cells} {d : ℕ}

lemma remove_one {b : Fin (d+1) → Field}
    (hu : Matched U) (hm : StrongMode (some T) U 0 ψ)
    (hb : ∀ i, L2Cell (some T) (b i)) (hp : pair (some T) ψ (b 0) ≠ 0)
    (hq : ∀ v, CellForm (some T) v → (∀ i, pair (some T) v.1 (b i) = 0) →
      0 ≤ cellQ (some T) U v) :
    ¬ Directions ℝ (Negative (some T) U) (d+1) := by
  let r (i : Fin d) := pair (some T) ψ (b i.succ) / pair (some T) ψ (b 0)
  let g (i : Fin d) := b i.succ - r i • b 0
  have hg (i) : L2Cell (some T) (g i) := (hb _).sub ((hb _).const_smul _)
  rw [← Fintype.card_fin d]
  apply at_most_below hg
  intro v hv ho
  let a := -pair (some T) v.1 (b 0) / pair (some T) ψ (b 0)
  have hh := hq _ ((hm.form.smul a).add hv) (by
    intro i
    change pair _ (a • ψ + v.1) _ = _
    rw [pair_add (hm.l2.const_smul _) hv.l2 (hb i),pair_smul]
    cases i using Fin.cases with
    | zero => exact (congrArg (· + _) (div_mul_cancel₀ _ hp)).trans (neg_add_cancel _)
    | succ j =>
      specialize ho j
      unfold g at ho
      rw [pair_comm,pair_sub (hb _) ((hb _).const_smul _) hv.l2,pair_smul,
        pair_comm _ (b j.succ),pair_comm _ (b 0),sub_eq_zero] at ho
      rw [ho]
      unfold r a
      ring)
  rw [cellQ_linear hu hm.form hv,← energy_self _ _ (jet ψ),hm.weak hm.form,
    hm.energy_left hv] at hh
  simpa using hh

lemma first_nonzero (hc : c.Lines) (hw : Wave c.upper W L) (ht : T = ((d+1:ℕ):ℝ)*(L/2)) :
    pair (some T) (dy W) (test L W (0 : Fin (d+1))) ≠ 0 := by
  have hl := hw.2.1
  rw [test_pair hl ht,block_int]
  simp only [Fin.val_zero,Nat.cast_zero,zero_mul,shift_zero]
  let g : Field := fun x => -(dy W x * (W*W) x)
  let A := region (some (L/2))
  have hW := hw.1.core hc.isUpper hw.2.2.1
  have hi : IntegrableOn g A := ((hW.second.decay.on_slab (L/2)).l2.integrable_mul
    ((hW.mul hW).decay.on_slab (L/2)).l2).neg
  have hh (x : Pt) (hx : x ∈ A) : 0 < g x :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (hw.2.2.2.2 _ _ hx)
      (mul_pos (hw.1.2.2 _) (hw.1.2.2 _)))
  intro he
  have hz : g =ᵐ[volume.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem (region_meas _)).mono
      (fun x hx => (hh x hx).le)) hi).mp (by unfold g; rw [integral_neg,region,he,neg_zero])
  have hg : Continuous g := (hW.second.smooth.continuous.mul (hW.mul hW).smooth.continuous).neg
  have he' := Measure.eqOn_of_ae_eq hz hg.continuousOn continuous_zero.continuousOn
    (by rw [(region_open _).interior_eq]; exact subset_closure)
  have hx : ((0,L/4) : Pt) ∈ A := ⟨by positivity,by linarith⟩
  exact (hh _ hx).ne' (he' hx)

theorem upper (hc : c.Lines) (hw : Wave c.upper W L) (hv : Variational c.upper L W)
    (ht : T = ((d+1:ℕ):ℝ)*(L/2)) (ha : Allowed (some T) W) :
    ¬ Directions ℝ (Negative (some T) (c.U W)) (d+1) := by
  have hm := hw.1.dy_mode hc.isUpper ha (show FiniteEnds (some T) W from ha.1)
  exact remove_one (b:=fun i : Fin (d+1) => test L W i) ((hc.matched_iff W).mpr (.inr hw.1))
    hm (fun i => test_l2 (hw.1.core hc.isUpper ha.2) L i) (first_nonzero hc hw ht)
    (fun _ h => nonnegative hc hv hw.2.2.2.1 ht ha.2 h)

end Tangential.Repeat
