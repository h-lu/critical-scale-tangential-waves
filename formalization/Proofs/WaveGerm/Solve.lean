module
public import Proofs.WaveGerm.Inverse

/-! A single nonlinear solution formula, flat with all phase derivatives for every qualifying regime. -/
@[expose] public noncomputable section
namespace Tangential.WaveGerm
open Set Filter Switching.Low
open scoped ContDiff Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {ι : Type} {s t a b r C : ℝ} {f u : ι → ℝ → E} {v : ι → ℝ → F} {i j n : ℕ}


variable [CompleteSpace E]

def choose (A : Op E) (Q : Bil E) (f : E) := solve (germ E).choose A Q f

theorem result {d : Regime ι} {A : ι → ℝ → Op E} (Q : Bil E)
    (ha : d.Jets false A) (hf : d.Jets true f)
    (hi : ∀ᶠ z in d.base, ∀ t, (A z t).IsInvertible)
    (hb : d.Rate false (fun z t => (A z t).inverse)) :
    let y := fun z t => choose (A z t) Q (f z t)
    d.Jets true y ∧ ∀ᶠ z in d.base, ∀ t, A z t (y z t) = f z t + Q (y z t) (y z t) := by
  let B := (germ E).choose
  let x := fun z t => (A z t).inverse (f z t)
  let L := fun z t => (ContinuousLinearMap.compL ℝ E E E (A z t).inverse).comp Q
  let T := fun z t => input (L z t) (x z t)
  have hA := ha.inverse hi hb
  have hx : d.Jets true x := hA.eval hf
  have hL : d.Jets false L :=
    (hA.map (ContinuousLinearMap.compL ℝ E E E)).comp (d.constant Q)
  have hT : d.Jets true T := hL.comp (hx.map (ContinuousLinearMap.apply ℝ E))
  have hB : d.Jets false (fun z t => B (T z t)) := hT.analytic (germ E).choose_spec.1
  refine ⟨hB.eval hx,?_⟩
  filter_upwards [hi,hT.vanish.eventually (germ E).choose_spec.2] with z hu hv t
  exact equation (hu t) B Q (f z t) (hv t)

end Tangential.WaveGerm
