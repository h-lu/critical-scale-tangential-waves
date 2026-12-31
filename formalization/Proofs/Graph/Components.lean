module
public import Proofs.Graph.Dense

/-! All seven components on graph coordinates, in the R2 order. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter
open scoped Topology
variable {T : ℝ} {c : Cells}

def D.entry : Fin 7 → D T →ₗ[ℝ] D T :=
  ![LinearMap.id,D.X,D.Y,D.X.comp D.X,D.X.comp D.Y,D.Y.comp D.Y,D.S]

lemma D.entry_val (i : Fin 7) (x : D T) : (D.entry i x).val = graphData x.val i := by
  fin_cases i <;> rfl

namespace Galerkin.Frame
variable (b : Frame c T)

lemma component_bound (i : Fin 7) (x : D T) :
    ‖D.embed (D.entry i x)‖ ≤ 4 * ‖b.input x‖ := by
  rw [D.norm,b.input_norm,D.entry_val]
  have hm (g : Field) : 0 ≤ N T g := massNorm_nonneg _ _
  have hn := hm (A c.upper x.val)
  have hx := x.good.grad_bound b.lines b.pos
  have hy := x.good.y_bound b.lines b.pos
  have h1 : ∀ g : Field, N T g ^ 2 ≤ N T (A c.upper x.val)^2 →
      N T g ≤ 4 * N T (A c.upper x.val) := fun g hg =>
    (le_of_sq_le_sq hg hn).trans (by linarith)
  fin_cases i
  · exact h1 _ ((le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _))
      (sq_nonneg _)).trans hx)
  · exact h1 _ ((le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _))
      (sq_nonneg _)).trans hx)
  · exact h1 _ ((le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hx)
  · exact x.good.xx_bound b.lines b.pos
  · exact h1 _ ((le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _))
      (sq_nonneg _)).trans hy)
  · exact h1 _ ((le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hy)
  · exact (x.good.position_bound b.lines b.pos).trans (by linarith only [hn])

def component (i : Fin 7) := (D.embed.comp (D.entry i)).extendOfNorm b.input
def graph := ContinuousLinearMap.pi b.component
def angularOp := - b.component 5

lemma component_input (i : Fin 7) (x : D T) : b.component i (b.input x) = D.embed (D.entry i x) :=
  LinearMap.extendOfNorm_eq (f:=D.embed.comp (D.entry i))
    b.input_dense ⟨4,b.component_bound i⟩ x
lemma graph_ae (x : D T) (i : Fin 7) :
    (b.graph (b.input x) i : Field) =ᵐ[volume.restrict (region (some T))] graphData x.val i := by
  change (b.component i _ : Field) =ᵐ[_] _
  rw [b.component_input,← D.entry_val]
  exact D.ae _
lemma angularOp_input (x : D T) : b.angularOp (b.input x) = D.embed ⟨_,x.good.angular⟩ := by
  rw [angularOp,neg_apply,b.component_input,← map_neg]
  rfl

lemma approximate (x : H T) :
    ∃ f : ℕ → D T, Tendsto (fun n => b.input (f n)) atTop (𝓝 x) := by
  obtain ⟨u,hu,hx⟩ := mem_closure_iff_seq_limit.mp (b.input_dense x)
  choose f hf using hu
  exact ⟨f,by simpa only [hf]⟩

theorem compact_R : IsCompactOperator b.R := by
  apply (isCompactOperator_iff_image_ball_subset_compact b.R.toLinearMap one_pos).mpr
  refine ⟨_,b.compact,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨f,hf⟩ := b.approximate x
  refine mem_closure_of_tendsto (b.R.continuous.continuousAt.tendsto.comp hf) ?_
  filter_upwards [hf.eventually (Metric.isOpen_ball.mem_nhds hx)] with n hn
  have hu := (f n).good.strong b.pos b.lines.isUpper
  change b.R (b.input (f n)) ∈ _
  rw [b.R_input]
  refine ⟨_,hu.form,hu.energy_bound.trans ?_,D.ae (f n)⟩
  rw [dist_zero_right,b.input_norm] at hn
  exact (mul_le_of_le_one_left (massNorm_nonneg _ _) ((hu.l2_bound b.lines).trans hn.le)).trans hn.le

end Galerkin.Frame
end Tangential

