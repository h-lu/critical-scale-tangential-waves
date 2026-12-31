module
public import Proofs.Layer.Improve

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Rates
namespace Model
variable {ι : Type*} {b : Model ι} {F : ι → Field} {n : ℕ}

lemma lap_reg {u : Field} (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lap u) :=
  (dx_smooth (dx_smooth h)).add (dy_smooth (dy_smooth h))

lemma vs (b : Model ι) (i : ι) : ContDiff ℝ ∞ (b.V i) := (b.us i).add (b.us i)
lemma op_reg (b : Model ι) (hf : ∀ i, ContDiff ℝ ∞ (F i)) (i : ι) :
    ContDiff ℝ ∞ (b.op F i) := (lap_reg (hf i)).sub ((b.vs i).mul (hf i))

lemma op_dx (b : Model ι) (hf : ∀ i, ContDiff ℝ ∞ (F i)) :
    b.op (fun i => dx (F i)) =
      (fun i => dx (b.op F i)) + (fun i => dx (b.V i))*F := by
  funext i
  have h₁ := (b.vs i).differentiable (by simp)
  have h₂ := (hf i).differentiable (by simp)
  simp only [op,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,lap_dx (hf i),
    dx_sub ((lap_reg (hf i)).differentiable (by simp)) (h₁.mul h₂),dx_mul h₁ h₂]
  abel

lemma op_dy (b : Model ι) (hf : ∀ i, ContDiff ℝ ∞ (F i)) :
    b.op (fun i => dy (F i)) =
      (fun i => dy (b.op F i)) + (fun i => dy (b.V i))*F := by
  funext i
  have h₁ := (b.vs i).differentiable (by simp)
  have h₂ := (hf i).differentiable (by simp)
  simp only [op,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,lap_dy (hf i),
    dy_sub ((lap_reg (hf i)).differentiable (by simp)) (h₁.mul h₂),dy_mul h₁ h₂]
  abel

lemma commutator (h : Higher b.Bound n F)
    (hx : Higher b.Bound n (fun i => dx (b.V i)))
    (hy : Higher b.Bound n (fun i => dy (b.V i)))
    (k : Higher b.Growth (n+1) (b.op F)) :
    Higher b.Growth n (b.op fun i => dx (F i)) ∧
    Higher b.Growth n (b.op fun i => dy (F i)) := by
  rw [b.op_dx h.base.1,b.op_dy h.base.1]
  exact ⟨Higher.add Growth.add k.2.1
    ((Higher.mul Bound.add Bound.mul hx h).map (fun _ a => a.growth)),
    Higher.add Growth.add k.2.2
    ((Higher.mul Bound.add Bound.mul hy h).map (fun _ a => a.growth))⟩

theorem next (h : Higher b.Bound n F)
    (hx : Higher b.Bound n (fun i => dx (b.V i)))
    (hy : Higher b.Bound n (fun i => dy (b.V i)))
    (k : Higher b.Growth (n+1) (b.op F)) : Higher b.Bound (n+1) F := by
  induction n generalizing F with
  | zero =>
    obtain ⟨h₁,h₂⟩ := commutator h hx hy k
    obtain ⟨hu,hv⟩ := gradient h.2.growth (lap_growth h.2 k.1.2) h.1
    have px := fun i => dx_smooth (h.1 i)
    have py := fun i => dy_smooth (h.1 i)
    exact ⟨h,⟨px,improve hu h₁.2 px⟩,⟨py,improve hv h₂.2 py⟩⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := commutator h hx hy k
    exact ⟨h,ih h.2.1 hx.1 hy.1 h₁,ih h.2.2 hx.1 hy.1 h₂⟩

end Model

end Tangential.Wall.Layer
