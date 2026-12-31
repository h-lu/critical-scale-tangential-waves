module
public import Proofs.CylStrip.Translate

/-! Passage of translation derivatives from smooth functions to the completed graph. -/
@[expose] public noncomputable section
namespace Tangential.CylStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

lemma tendsto_move (b : Frame c T) (hχ : Strip T R χ) {X : ℕ → H T}
    (hx : Tendsto X atTop (𝓝 x)) :
    TendstoUniformly (fun n t => move hχ t (X n)) (fun t => move hχ t x) atTop := by
  have hh : Tendsto (fun n => ‖hχ.pack‖ * ‖x-X n‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=x) |>.sub hx).norm.const_mul ‖hχ.pack‖
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn t
  rw [dist_eq_norm,← map_sub]
  exact (move_le b hχ _ _).trans_lt hn

lemma cont_move (b : Frame c T) (hχ : Strip T R χ) (x : H T) :
    Continuous fun t => move hχ t x := by
  obtain ⟨f,hf,hx⟩ := mem_closure_iff_seq_limit.mp (D.embed_dense b x)
  apply (tendsto_move b hχ hx).continuous
  apply Frequently.of_forall
  intro n
  obtain ⟨g,hg⟩ := hf n
  simp_rw [← hg,move_embed b]
  exact (read_smooth _ _).continuous

lemma row_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b c d : E) :
    dist (row a b) (row c d) ≤ dist a c + dist b d := by
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [sub_apply,row_apply,row_apply,add_sub_add_comm,← smul_sub,← smul_sub,add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _)
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _)

lemma tendsto_row {X Y : ℕ → Pt → H T} {F G : Pt → H T} (hx : TendstoUniformly X F atTop)
    (hy : TendstoUniformly Y G atTop) :
    TendstoUniformly (fun n t => row (X n t) (Y n t)) (fun t => row (F t) (G t)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hx _ (half_pos hε),
    Metric.tendstoUniformly_iff.mp hy _ (half_pos hε)] with n ha hb t
  exact (row_bound ..).trans_lt ((add_lt_add (ha t) (hb t)).trans_eq (add_halves ε))

lemma extend_deriv (b : Frame c T) (hχ : Strip T R χ) (L M N : H T →L[ℝ] H T)
    (h : ∀ (u : D T) (t : Pt), HasFDerivAt (fun q => move hχ q (L (b.input u)))
      (row (move hχ t (M (b.input u))) (move hχ t (N (b.input u)))) t)
    (x : H T) (t : Pt) : HasFDerivAt (fun q => move hχ q (L x))
      (row (move hχ t (M x)) (move hχ t (N x))) t := by
  obtain ⟨u,hu⟩ := b.approximate x
  exact hasFDerivAt_of_tendstoUniformly
    (tendsto_row (tendsto_move b hχ ((M.continuous.tendsto _).comp hu))
      (tendsto_move b hχ ((N.continuous.tendsto _).comp hu)))
    (fun n => h (u n)) (fun q => (((move hχ q).comp L).continuous.tendsto _).comp hu) t

end Tangential.CylStrip
