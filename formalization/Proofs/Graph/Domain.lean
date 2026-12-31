module
public import Proofs.Graph.Regular

/-! The seven physical graph coordinates and the graph norm in R2. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter
variable {f : Field} {V : Line} {M : ℝ} {c : Cells} {v : GraphJet}

lemma Core.domain (hf : Core tau f) : GraphDomain (graphJet f) := by
  have aux {g : Field} (h : Core tau g) :
      WeakJet Set.univ (jet g) ∧ PeriodJet tau (jet g) ∧ SquareJet (slab tau) (jet g) :=
    ⟨(h.form tau_pos).1,(h.form tau_pos).2.2.2,(h.form tau_pos).2.1.1⟩
  refine ⟨fun j hj => ?_,hf.position.l2⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
  rcases hj with rfl | rfl | rfl
  · exact aux hf
  · have he : secondS (graphJet f) = jet (dx f) := by
      simp only [graphJet,secondS,jet,commute (c2 hf.smooth)]
    rw [he]
    exact aux hf.first
  exact aux hf.second

lemma GraphDomain.squares (hv : GraphDomain v) :
    L2Cell (some tau) v.1.1 ∧ L2Cell (some tau) v.1.2.1 ∧ L2Cell (some tau) v.1.2.2 ∧
    L2Cell (some tau) v.2.1 ∧ L2Cell (some tau) v.2.2.1 ∧ L2Cell (some tau) v.2.2.2 ∧
    L2Cell (some tau) (fun x => x.1*v.1.1 x) := by
  obtain ⟨h₁,h₂,h₃⟩ := (hv.1 v.1 (by simp)).2.2
  exact ⟨h₁,h₂,h₃,(hv.1 (secondS v) (by simp)).2.2.2.1,(hv.1 (secondZ v)
    (by simp)).2.2.2.1,(hv.1 (secondZ v) (by simp)).2.2.2.2,hv.2⟩

lemma GraphDomain.potential (hv : GraphDomain v) (hV : IsUpper V)
    (hb : ∀ s, |V s - (|s|)| ≤ M) :
    L2Cell (some tau) (liftLine V*v.1.1) ∧
    N tau (liftLine V*v.1.1) ≤ N tau (fun x => x.1*v.1.1 x) + M*N tau v.1.1 := by
  let u : Field := fun x => |x.1| *v.1.1 x
  let g := fun x : Pt => V x.1 - |x.1|
  have hg : Continuous g := (hV.continuous.comp continuous_fst).sub continuous_fst.abs
  obtain ⟨hi,hn⟩ := massNorm_mul hv.squares.1 hg (fun x => hb x.1)
  have hu : L2Cell (some tau) u := by
    have hm : AEStronglyMeasurable u (volume.restrict (slab tau)) := continuous_fst.abs.aestronglyMeasurable.mul hv.squares.1.aestronglyMeasurable
    exact hv.2.mono hm (Eventually.of_forall fun x => by simp [u,Real.norm_eq_abs])
  have he : N tau u = N tau (fun x => x.1*v.1.1 x) := by
    simp only [N,massNorm,l2Norm,sqMass,u,mul_pow,sq_abs]
  have hh : liftLine V*v.1.1 = u+g*v.1.1 := by
    ext x
    simp only [Pi.mul_apply,Pi.add_apply,u,g,liftLine]
    ring
  rw [hh,← he]
  exact ⟨hu.add hi,(massNorm_add hu hi).trans (add_le_add le_rfl hn)⟩

def graphOp (V : Line) (r : ℝ) (v : GraphJet) :=
  (2:ℝ) • (liftLine V*v.1.1) - (v.2.1 + r^2 • v.2.2.2)

lemma graphOp_eq (V : Line) (r : ℝ) (f : Field) :
    graphOp V r (graphJet f) = A V f + (r^2-1) • K f := by
  ext x
  simp only [graphOp,graphJet,A,K,lap,Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul]
  ring

theorem graph_bound (hV : IsUpper V) (r : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ v, GraphDomain v →
    L2Cell (some tau) (graphOp V r v) ∧ N tau (graphOp V r v) ≤ C*graphNorm v := by
  obtain ⟨M,hb⟩ := hV.matched.2.2
  have hm := (abs_nonneg _).trans (hb 0)
  refine ⟨2*(1+M)+1+r^2,by positivity,fun v hv => ?_⟩
  obtain ⟨hi,hn⟩ := hv.potential hV hb
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hv.squares
  have hx := h₄.add (h₆.const_smul (r^2))
  refine ⟨(hi.const_smul (2:ℝ)).sub hx,?_⟩
  apply (massNorm_sub (hi.const_smul (2:ℝ)) hx).trans
  have hh := massNorm_add h₄ (h₆.const_smul (r^2))
  rw [massNorm_smul _ h₆,abs_of_nonneg (sq_nonneg r)] at hh
  rw [massNorm_smul _ hi,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) hh).trans ?_
  have hg : ∀ f : Field, 0 ≤ N tau f := massNorm_nonneg _
  have hle : N tau v.1.1 ≤ graphNorm v ∧ N tau v.2.1 ≤ graphNorm v ∧
      N tau v.2.2.2 ≤ graphNorm v ∧ N tau (fun x => x.1*v.1.1 x) ≤ graphNorm v := by
    simp only [graphNorm]
    unfold N massNorm at hg ⊢
    simp only [region] at hg ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hg v.1.1,hg v.1.2.1,hg v.1.2.2,hg v.2.1,hg v.2.2.1,
      hg v.2.2.2,hg (fun x => x.1*v.1.1 x)]
  linarith only [hle.2.1,hle.2.2.2,mul_le_mul_of_nonneg_left hle.1 hm,
    mul_le_mul_of_nonneg_left hle.2.2.1 (sq_nonneg r)]

end Tangential
