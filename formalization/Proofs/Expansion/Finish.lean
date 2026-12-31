module
public import Proofs.Expansion.Estimate

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {a C : ℝ}

def physical (g : Geometry) (A : ℝ → Field) : Data :=
  fun h z => g.Bh A h (g.tube z.1 (h*z.2))

lemma period (b : Jet.Chart g) (hs : Small fun t => Selected g A t a C) :
    Repeat g.ell (smoothTrace g (b.view A)) := by
  filter_upwards [(covariant_view b hs).agree b.geo] with h he y s
  rw [he]
  simp only [trace,Jet.Chart.view,b.geo.periodic y,b.geo.frame.n_period y]

lemma agrees (b : Jet.Chart g) (hs : Small fun t => Selected g A t a C) :
    EqualsNear (b.δ/2) (smoothTrace g (b.view A)) (physical g A) := by
  filter_upwards [(covariant_view b hs).agree b.geo,small_one] with h he hp p hδ
  have hn : ‖p.2 • g.normal p.1‖ ≤ |p.2| := by
    simpa [norm_pair] using normal_bound b.geo p.1 (p.2,0)
  have hz := (mul_le_mul_of_nonneg_left hn hp.1.le).trans
    (hδ.le.trans (half_le_self b.positive.le))
  rw [he,trace,b.view_val hp.1 _ _ hz,physical,Blowup.move,smul_smul]
  rfl

theorem upperExpansion (hg : g.Admissible) (hc : c.Lines) (ha : 0 < a) (hC : 0 < C)
    (hs : Small fun t => Selected g A t a C) : g.UpperExpansion c A := by
  obtain ⟨b⟩ := chart_exists hg
  let F := smoothTrace g (b.view A)
  have hd := half_pos b.positive
  have hk := half_lt_self b.positive
  have hv := covariant_view b hs
  have hi (n) := b.cartesian hc ha hC hs n
  have hf : Series (b.δ/2) F := (trace_series hg hd hk (hi 0).base).congr
    ((hv.agree hg).mono fun _ ht => ht.symm)
  have h : All (b.δ/2) F := fun n => regular hd hf (transfer hg hd hk hv (hi n))
  refine ⟨term F,?_,term_smooth h hd (period b hs),term_growth h hd,
    fun l i j _ hb => estimate h hd (agrees b hs) l i j hb⟩
  funext p
  apply tendsto_nhds_unique (h.first hd p)
  rw [← normal_value hg]
  refine (b.principal_limit hc ha hC hs _ _).congr' ?_
  exact (hv.agree hg).mono fun _ ht => congrFun ht.symm p

end Tangential.Wall.Expansion
