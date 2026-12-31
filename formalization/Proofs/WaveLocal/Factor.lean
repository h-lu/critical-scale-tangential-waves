module
public import Proofs.Neumann.Patch
public import Mathlib.Analysis.Normed.Operator.Banach

/-! Recovering bounded form-space maps from their mass coordinates. -/
@[expose] public noncomputable section
namespace Tangential.WaveLocal
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

section
variable {E G L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]

lemma upgrade (A : E →L[ℝ] L) (B : G →L[ℝ] L) (hB : Function.Injective B)
    (w : E → G) (hw : ∀ e, B (w e) = A e) : ∃ R : E →L[ℝ] G, ∀ e, R e = w e := by
  let R : E →ₗ[ℝ] G :=
    { toFun := w
      map_add' := fun x y => hB (by rw [hw,map_add,map_add,hw,hw])
      map_smul' := fun t x => hB (by simp only [RingHom.id_apply,hw,map_smul]) }
  have hi : (R.graph : Set (E × G)) = {p | B p.2 = A p.1} := by
    ext p
    change p.2 = R p.1 ↔ B p.2 = A p.1
    rw [← hw, hB.eq_iff]; rfl
  have hc : Continuous R := R.continuous_of_isClosed_graph (by
    rw [hi]
    exact isClosed_eq (B.continuous.comp continuous_snd) (A.continuous.comp continuous_fst))
  exact ⟨⟨R,hc⟩,fun _ => rfl⟩

end

lemma cut_congr (hO : IsOpen O) (hc : Cut O η) (h : u =ᵐ[μ (side O)] v) :
    η*u =ᵐ[μ Flat.D] η*v := by
  have he : ∀ᵐ p ∂μ Flat.D, p ∈ O → u p = v p := by
    rw [← ae_restrict_iff' hO.measurableSet,μ,Measure.restrict_restrict hO.measurableSet,
      inter_comm]; exact h
  filter_upwards [he] with p hp
  by_cases hz : p ∈ O
  · simp only [Pi.mul_apply,hp hz]
  simp only [Pi.mul_apply,hc.zero hz,zero_mul]

set_option maxHeartbeats 550000 in
lemma mass_map (hs : IsOpen S) (h : Patch S c O) (hc : Cut O η) :
    ∃ R : H S →L[ℝ] M, ∀ e, ⇑(R e) =ᵐ[μ Flat.D] η * (⇑e ∘ c.φ) := by
  have hl (e : H S) : L Flat.D (η*(⇑e ∘ c.φ)) :=
    (h.agree hs).image hc ((Lp.memLp e).comp_measurePreserving (c.mapped hs))
  let V := fun e => (hl e).toLp _
  have hv (e) : ⇑(V e) =ᵐ[μ Flat.D] η * (⇑e ∘ c.φ) := (hl e).coeFn_toLp
  let A : H S →ₗ[ℝ] M :=
    { toFun := V
      map_add' := by
        intro e f
        apply Lp.ext
        refine (hv _).trans ((cut_congr h.opened hc (h.ae hs (Lp.coeFn_add e f))).trans ?_)
        exact (EventuallyEq.of_eq (mul_add _ (⇑e ∘ c.φ) (⇑f ∘ c.φ))).trans
          ((Lp.coeFn_add ..).trans ((hv e).add (hv f))).symm
      map_smul' := by
        intro t e
        apply Lp.ext
        refine (hv _).trans ((cut_congr h.opened hc (h.ae hs (Lp.coeFn_smul t e))).trans ?_)
        exact (EventuallyEq.of_eq (mul_smul_comm t η (⇑e ∘ c.φ))).trans
          ((Lp.coeFn_smul ..).trans ((hv e).const_smul t)).symm }
  have hn (e) : ‖A e‖ ≤ ‖hc.weight‖ * ‖e‖ := by
    let B := Lp.compMeasurePreservingₗᵢ ℝ c.φ (c.mapped hs) (p:=2) (E:=ℝ)
    have hb : ⇑(B e) =ᵐ[μ (c.dom S)] ⇑e ∘ c.φ := Lp.coeFn_compMeasurePreserving _ _
    have he : ‖V e‖^2 = ‖Wall.mult hc.weight (B e)‖^2 := by
      rw [sq_eq (hv e),sq_eq (Wall.mult_rep hc.weight hb)]
      exact (h.agree hs).symm.transfer (fun p => (η * (⇑e ∘ c.φ)) p ^ 2)
        (fun p hp => by simp [hc.zero hp])
    exact (le_of_sq_le_sq he.le (norm_nonneg _)).trans ((Wall.mult_norm _ _).trans_eq
      (congrArg _ (B.norm_map e)))
  exact ⟨A.mkContinuous _ hn,hv⟩

end Tangential.WaveLocal
