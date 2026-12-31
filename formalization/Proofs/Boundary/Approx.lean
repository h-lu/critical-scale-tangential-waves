module
public import Proofs.Boundary.Compare

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u v : Field} {b : ℝ}

lemma smooth_dense [CompactSpace (↥(closure S))] :
    Dense {F : Space S | ∃ f : Field, ∃ hf : ContDiff ℝ ∞ f, F = restrict hf.continuous.continuousOn} := by
  intro F
  obtain ⟨g,hg⟩ := F.exists_restrict_eq isClosed_closure
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨f,hf,hh,_⟩ := g.continuous.exists_contDiff_approx ⊤ (ε:=fun _ => ε/2)
    continuous_const (fun _ => half_pos he)
  refine ⟨restrict hf.continuous.continuousOn,⟨f,hf,rfl⟩,lt_of_le_of_lt ?_ (half_lt_self he)⟩
  rw [← hg,dist_comm,ContinuousMap.dist_le (half_pos he).le]
  exact fun x => (hh _).le

lemma Domain.shift_const (h : Domain S) (hu : Classical S u) (hn : Neumann S u) (d : ℝ) :
    Classical S (u + fun _ => d) ∧ Neumann S (u + fun _ => d) ∧
    ∀ x ∈ S, lap (u + fun _ => d) x = lap u x := by
  refine ⟨⟨hu.1.add contDiffOn_const,hu.2.add contDiffOn_const⟩,
    fun x hx f hf => ?_,fun x hx => ?_⟩
  · have he := (hu.1.differentiableOn (by simp) x hx.1).hasFDerivWithinAt.add_const d
    change HasFDerivWithinAt (u + fun _ => d) _ _ _ at he
    rw [he.fderivWithin (h.unique _ hx.1)]
    exact hn _ hx f hf
  rw [lap_add (hu.2.contDiffAt (h.opened.mem_nhds hx)) contDiffAt_const,lap_const,Pi.zero_apply,add_zero]

lemma Domain.upper (h : Domain S) (hu : Classical S u) (hv : Classical S v)
    (hn : Neumann S u) (hm : Neumann S v)
    (hi : ∀ x ∈ S, -lap u x + u x ≤ -lap v x + v x + b) :
    ∀ x ∈ closure S, u x ≤ v x + b := by
  obtain ⟨hc,hd,he⟩ := h.shift_const hv hm b
  apply h.compare hu hc hn hd (a:=1) one_pos
  intro x hx _
  rw [he _ hx,Pi.add_apply]
  linarith only [hi _ hx]

lemma Domain.estimate (h : Domain S) (hu : Classical S u) (hv : Classical S v)
    (hn : Neumann S u) (hm : Neumann S v)
    (hi : ∀ x ∈ S, |(-lap u x + u x) - (-lap v x + v x)| ≤ b) :
    ∀ x ∈ closure S, |u x - v x| ≤ b := by
  have h₁ := h.upper hu hv hn hm (b:=b)
    (fun x hx => by linarith only [(abs_le.mp (hi x hx)).2])
  have h₂ := h.upper hv hu hm hn (b:=b)
    (fun x hx => by linarith only [(abs_le.mp (hi x hx)).1])
  intro x hx
  exact abs_le.mpr ⟨by linarith only [h₂ x hx],by linarith only [h₁ x hx]⟩

end Tangential.Wall
