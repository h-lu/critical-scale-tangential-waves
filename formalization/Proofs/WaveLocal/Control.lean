module
public import Proofs.WaveLocal.Hessian

/-! Patching local estimates with a nonnegative integrable majorant. -/
@[expose] public noncomputable section
namespace Tangential.WaveLocal
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

def Control (S K : Set Pt) :=
  ∃ C > (0:ℝ), ∀ e : H S, ∀ u : Field, Rep (Wall.inverse S e) (jet u) →
    ContDiffOn ℝ ∞ u S → ∃ b : Field, (∀ p, 0 ≤ b p) ∧ IntegrableOn b S ∧
      (∫ p in S, b p) ≤ C*‖e‖^2 ∧
      ∀ᵐ p ∂μ (S ∩ K), density u p ≤ b p + 2*(lap u p)^2

lemma Control.empty (S : Set Pt) : Control S ∅ :=
  ⟨1,one_pos,fun e _ _ _ => ⟨0,fun _ => le_rfl,integrableOn_zero,by simp,by simp⟩⟩

lemma Control.mono {K L : Set Pt} (hk : Control S L) (h : K ⊆ L) : Control S K := by
  obtain ⟨C,hC,he⟩ := hk
  refine ⟨C,hC,fun e u hu hs => ?_⟩
  obtain ⟨b,hb,hi,hj,hd⟩ := he e u hu hs
  exact ⟨b,hb,hi,hj,ae_restrict_of_ae_restrict_of_subset
    (inter_subset_inter_right S h) hd⟩

lemma Control.union {K L : Set Pt} (hk : Control S K) (hl : Control S L) :
    Control S (K ∪ L) := by
  obtain ⟨C,hC,he⟩ := hk
  obtain ⟨B,hB,hf⟩ := hl
  refine ⟨C+B,by positivity,fun e u hu hs => ?_⟩
  obtain ⟨b,hb,hi,hj,hd⟩ := he e u hu hs
  obtain ⟨d,hp,hq,hr,ht⟩ := hf e u hu hs
  refine ⟨b+d,fun p => add_nonneg (hb p) (hp p),hi.add hq,?_,?_⟩
  · erw [integral_add hi hq,add_mul]
    exact add_le_add hj hr
  rw [inter_union_distrib_left,ae_restrict_union_iff]
  exact ⟨hd.mono fun p h => h.trans (add_le_add_left (le_add_of_nonneg_right (hp p)) _),
    ht.mono fun p h => h.trans (add_le_add_left (le_add_of_nonneg_left (hb p)) _)⟩

def backSquare (c : Shear) (v : M) : Field :=
  (Flat.D.indicator (fun p => v p ^ 2)) ∘ c.φ.symm

lemma bs_nonneg (c : Shear) (v : M) (p : Pt) : 0 ≤ backSquare c v p :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

lemma bs_int (c : Shear) (v : M) :
    Integrable (backSquare c v) ∧ (∫ p, backSquare c v p) = ‖v‖^2 := by
  have hi : IntegrableOn (fun p => v p ^ 2) Flat.D :=
    by simp only [sq]; exact (Lp.memLp v).integrable_mul (Lp.memLp v)
  refine ⟨c.preserves_back.integrable_comp_of_integrable (hi.integrable_indicator opened.measurableSet),?_⟩
  erw [backSquare,c.preserves_back.integral_comp c.φ.symm.measurableEmbedding,
    integral_indicator opened.measurableSet,sq_eq (u:=v) EventuallyEq.rfl]
  rfl

lemma bs_bound (c : Shear) (R : H S →L[ℝ] M) (e : H S) :
    (∫ p in S, backSquare c (R e) p) ≤ ‖R‖ ^ 2 * ‖e‖^2 :=
  (setIntegral_le_integral (bs_int c (R e)).1 (Eventually.of_forall (bs_nonneg c (R e)))).trans
    ((bs_int c (R e)).2.le.trans (by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm e) _))

end Tangential.WaveLocal
