module
public import Proofs.StressPath.Inverse

/-! The map between two fixed periods is bounded on the graph space.
On the common smooth core its action is the physical dilation. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin Filter MeasureTheory
open scoped Topology
variable {c : Cells} {T L r : ℝ} {W : Field}

def D.rescale (he : r*L = T) : D T →ₗ[ℝ] D L where
  toFun f := ⟨_,f.good.stretch he⟩
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' a x := Subtype.ext (map_smul _ a x.val)

namespace Galerkin.Frame
variable (b : Frame c T) (d : Frame c L)

def periodMap (he : r*L = T) :=
  (d.input.comp (D.rescale he)).extendOfNorm b.input

lemma periodMap_input (hr : 0 < r) (he : r*L = T) (w : D T) :
    b.periodMap d he (b.input w) = d.input (D.rescale he w) := by
  refine LinearMap.extendOfNorm_eq (f:=d.input.comp (D.rescale he)) b.input_dense
    ⟨Real.sqrt r⁻¹*‖b.principal r‖,fun v => ?_⟩ w
  rw [LinearMap.comp_apply,d.input_norm]
  change N L (A c.upper (stretch r v.val)) ≤ _
  erw [A_stretch,massNorm_stretch (b.speedCore r v).good.l2 hr he,mul_assoc]
  have h := (b.principal r).le_opNorm (b.input v)
  rw [b.principal_input,D.norm] at h
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

def source (b : Frame c T) (W : Field) : H T := by
  classical
  exact if h : Core T W then b.input ⟨W,h⟩ else 0

lemma source_of_core (h : Core T W) : b.source W = b.input ⟨W,h⟩ := by
  unfold source
  exact dite_eq_left h

lemma source_of_image {x : H T} (h : Core T (b.B x)) : b.source (b.B x) = x := by
  rw [b.source_of_core h,b.represented h]

lemma source_rescale (hr : 0 < r) (he : r*L = T) {x : H T} (hx : Core T (b.B x)) (a : ℝ) :
    d.source (stretch r (shift (b.B x) a)) = b.periodMap d he (b.act (.rotate a) x) := by
  rw [d.source_of_core ((hx.rotate a).stretch he)]
  conv_rhs => rw [← b.represented hx,b.act_input,b.periodMap_input d hr he]
  rfl

end Galerkin.Frame

lemma analytic_profiles (b : Frame c tau) {p : ℝ → Field} {S : Set ℝ}
    (hp : ∀ u ∈ S, Core tau (p u)) (ha : AnalyticOnNhd ℝ (fun u => b.source (p u)) S) :
    AnalyticProfiles p S := by
  refine ⟨fun u => b.graph (b.source (p u)),fun u hu => (b.graph.analyticAt _).comp (ha u hu),
    fun u hu => ⟨c2 (hp u hu).smooth,(hp u hu).period,fun i => ?_⟩⟩
  change (b.graph (b.source (p u)) i : Field) =ᵐ[volume.restrict (region (some tau))] graphData (p u) i
  rw [b.source_of_core (hp u hu)]
  exact b.graph_ae _ _

end Tangential
