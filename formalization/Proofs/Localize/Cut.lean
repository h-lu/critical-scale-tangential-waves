module
public import Proofs.Shear.Direction

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {O S : Set Pt} {η ζ f : Field} {p : Pt}

lemma Cut.x (h : Cut O η) : Cut O (dx η) :=
  let t := Flat.test_dx (S:=O) (φ:=η) ⟨h.smooth,h.compact,h.inside⟩
  ⟨t.1,t.2.1,t.2.2⟩
lemma Cut.y (h : Cut O η) : Cut O (dy η) :=
  let t := Flat.test_dy (S:=O) (φ:=η) ⟨h.smooth,h.compact,h.inside⟩
  ⟨t.1,t.2.1,t.2.2⟩

lemma Cut.iter (h : Cut O η) (n : ℕ) : Cut O (dx^[n] η) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply'];exact ih.x

def Cut.weight (h : Cut O η) : SupField :=
  let hk := h.compact.exists_bound_of_continuous h.smooth.continuous
  BoundedContinuousFunction.ofNormedAddCommGroup η h.smooth.continuous hk.choose hk.choose_spec

lemma Cut.apply (h : Cut O η) (p : Pt) : h.weight p = η p := rfl

lemma Cut.moving (h : Cut O η) : ContDiff ℝ ∞ (Flat.move h.weight) := by
  let A := fun i => (h.iter i).weight
  have hi (i) : Flat.Step (A i) (A (i+1)) :=
    Flat.step_of_dx ((h.iter i).smooth.differentiable (by simp)) (by
      change dx (dx^[i] η) = dx^[i+1] η
      rw [Function.iterate_succ_apply'])
  exact Flat.smooth_move _ hi 0

lemma Cut.mass (h : Cut O η) (S : Set Pt) : Wall.L S η :=
  h.smooth.continuous.memLp_of_hasCompactSupport h.compact

lemma Cut.mul_L (h : Cut O η) (hf : L S f) : L S (η*f) := prodL h.weight hf

lemma Cut.zero (h : Cut O η) (hp : p ∉ O) : η p = 0 :=
  image_eq_zero_of_notMem_tsupport fun e => hp (h.inside e)

def Padded (η ζ : Field) := ∀ p ∈ tsupport η, ∀ᶠ q in 𝓝 p, ζ q = 1

lemma Cut.pad (h : Cut O η) (hO : IsOpen O) : ∃ ζ, Cut O ζ ∧ Padded η ζ :=
  cut_exists hO h.compact.isCompact h.inside

lemma one_jet (h : ∀ᶠ q in 𝓝 p, ζ q = 1) : ζ p = 1 ∧ dx ζ p = 0 ∧ dy ζ p = 0 := by
  have he : ζ =ᶠ[𝓝 p] (fun _ => 1) := h
  have hx := he.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds :
    Tendsto (fun s : ℝ => (s,p.2)) (𝓝 p.1) (𝓝 p))
  have hy := he.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id :
    Tendsto (fun s : ℝ => (p.1,s)) (𝓝 p.2) (𝓝 p))
  exact ⟨h.self_of_nhds,hx.deriv_eq.trans (deriv_const ..),hy.deriv_eq.trans (deriv_const ..)⟩

lemma Cut.off (h : Cut O η) (hp : p ∉ tsupport η) :
    η p = 0 ∧ dx η p = 0 ∧ dy η p = 0 := by
  have hh : Cut (tsupport η) η := ⟨h.smooth,h.compact,subset_rfl⟩
  exact ⟨hh.zero hp,hh.x.zero hp,hh.y.zero hp⟩

end Tangential.Wall
