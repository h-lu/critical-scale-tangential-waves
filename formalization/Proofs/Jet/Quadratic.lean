module
public import Proofs.Jet.Linear

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {δ a : ℝ} {F R : Family} {f r : Sheet}

lemma quadratic_step (hs : Solves δ F F R) (hf : Nice f)
    (he : ∀ y z, lap (f y) z = f y z * f y z + r y z) :
    Solves δ (step F f) (F+fixed f) (step R r) := by
  filter_upwards [hs] with h hs
  refine ⟨fun y => step_smooth (hs.1 y) hf,fun y z hz => ?_⟩
  simp only [step_lap (hs.1 y) hf,hs.2 y z hz,he,Pi.add_apply,fixed,step_val]
  ring

/-- All orders follow from linear comparison at the positive branch.
Only the forcing term and its leading coefficient are input data. -/
theorem quadratic (hd : 0 < δ) (ha : 0 < a) (hp : Positive δ a (F+fixed f))
    (hs : Solves δ F F R) (hF : Moderate δ F) (hf : Nice f)
    (he : ∀ y z, lap (f y) z = f y z * f y z + r y z)
    (hr : ∀ n, Expands δ n (step R r)) (n : ℕ) : Expands δ (n+1) F := by
  have ht := quadratic_step hs hf he
  have hm := step_control hd ha hp hF hf (hr 0).moderate ht
  induction n with
  | zero => exact ⟨f,hf,hm⟩
  | succ n ih =>
    exact ⟨f,hf,linear hd ha hp ht hm (ih.add (Expands.constant hf)) (hr _)⟩

end Tangential.Wall.Jet
