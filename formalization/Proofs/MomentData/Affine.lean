module
public import Proofs.MomentFlux.Values

/-! The action and its reflection depend affinely on the spectral parameter. -/
@[expose] public noncomputable section
namespace Tangential.MomentData
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize MomentFlux TubeMeasure Reflection TubeWeak TubeSource Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η y : ℝ} {R r f u v : Field} {b : Setup g h R}
  {A θ Y : ℕ → ℝ} {F : ℕ → Field} {w : Double} {W : ℕ → Double}
  {P : ℝ → Field}


structure Affine (g : Geometry) (h : ℝ) (P : ℝ → Field) : Prop where
  profile : ∀ a, TubeLap.Profile g h (P a)
  formula : ∀ a p, P a p = (1-a)*P 0 p + a*P 1 p

def action (g : Geometry) (h : ℝ) (u r : Field) (a : ℝ) := TubeLap.D g h (pot g h u a) r

lemma action_affine (b : Setup g h R) (hu : g.Solution h u) (hr : TubeLap.Profile g h r) :
    Affine g h (action g h u r) := by
  refine ⟨fun a => hr.action b (TubeWeak.regular b.geo hu a),fun a p => ?_⟩
  simp only [action,TubeLap.D,pot]
  ring

lemma Affine.pair (k : Affine g h P) (b : Setup g h R) (hf : Fiber g h y f) (a : ℝ) :
    g.sectionPair h f (P a) y =
      (1-a)*g.sectionPair h f (P 0) y + a*g.sectionPair h f (P 1) y := by
  have h0 := on_line b (k.profile 0) y
  have h1 := on_line b (k.profile 1) y
  simpa only [zero_mul,add_zero] using TubeWeak.linear (φ:=P a) b.geo hf h0 h1 h0
    (1-a) a 0 (fun s => by simpa only [zero_mul,add_zero] using k.formula a (y,s))

lemma Affine.reflect (k : Affine g h P) (b : Setup g h R) :
    Affine g h (fun a => mirror g h R (P a)) := by
  refine ⟨fun a => moving b (k.profile a),fun a p => ?_⟩
  have he := k.pair b (b.fiber p.1) a
  simp only [mirror_eq,coeff_swap g h p.1 R (P a),coeff_swap g h p.1 R (P 0),
    coeff_swap g h p.1 R (P 1),he,k.formula a p]
  ring

end Tangential.MomentData
