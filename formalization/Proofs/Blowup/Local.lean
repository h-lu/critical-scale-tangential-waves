module
public import Proofs.Layer.Finish

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- Bounds on fixed compact sets allow the rescaled domain to grow. -/
def Limited (F : ℕ → Field) : Prop :=
  ∀ K, IsCompact K → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Uniform K (F n) C

def Follows (F : ℕ → Field) (f : Field) : Prop :=
  ∀ x, ∀ a : ℕ → Pt, Tendsto a atTop (𝓝 x) →
    Tendsto (fun n => F n (a n)) atTop (𝓝 (f x))

variable {F G : ℕ → Field} {f : Field}

lemma Limited.subseq (h : Limited F) {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop) :
    Limited (F ∘ σ) := by
  intro K hK
  obtain ⟨C,hC,hb⟩ := h K hK
  exact ⟨C,hC,hs.eventually hb⟩

lemma Follows.point (h : Follows F f) (x : Pt) :
    Tendsto (fun n => F n x) atTop (𝓝 (f x)) := h x _ tendsto_const_nhds

lemma Limited.lip (hc : ∀ n, ContDiff ℝ 2 (F n)) (h : Limited F)
    (k : Limited (fun n => lap (F n))) (x : Pt) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ y, dist x y < 1 →
      dist (F n x) (F n y) ≤ L * dist x y := by
  obtain ⟨M,hM,hm⟩ := h _ (isCompact_closedBall x 2)
  obtain ⟨B,hB,hb⟩ := k _ (isCompact_closedBall x 2)
  let A := 2*M+B+1
  have hp : 0 < A := by unfold A;positivity
  refine ⟨A+A,add_pos hp hp,?_⟩
  filter_upwards [hm,hb] with n hn ht z hz
  refine square_lip ((hc n).differentiable (by simp)) hp.le (fun p hp' => ?_) hz
  have hi : square p 1 ⊆ Metric.closedBall x 2 := fun y hy => Metric.mem_closedBall.mpr
    ((dist_triangle y p x).trans (by linarith only [Layer.Model.dist_square hy,Layer.Model.dist_square hp']))
  have h₁ := fun y hy => hn y (hi hy)
  have h₂ := fun y hy => ht y (hi hy)
  exact ⟨local_dx_bound (hc n) hM.le hB.le h₁ h₂,local_dy_bound (hc n) hM.le hB.le h₁ h₂⟩

end Tangential.Wall.Blowup
