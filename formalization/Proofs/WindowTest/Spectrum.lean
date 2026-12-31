module
public import Proofs.TraceWindow.Uniform

/-! Spectral lower bound on compact tests when the physical window is empty. -/
@[expose] public noncomputable section
namespace Tangential.WindowTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall TubeMeasure
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B h a C δ : ℝ} {ξ : Line}
  {H E : Steps} {U : Solutions} {i : ℕ → ℕ} {u f : Field}

  {φ V W ψ : Field} {ρ y : ℝ}


def Miss (g : Geometry) (h : ℝ) (u : Field) (δ : ℝ) :=
  ∀ i : ℕ, 1 ≤ i → δ < |g.eigenvalue h u i|

lemma parseval {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [CompleteSpace D] (e : HilbertBasis ℕ ℝ D) {x z : D} {l : ℕ → ℝ}
    (hd : 0 < δ) (hg : ∀ i, δ < |l i|)
    (hp : ∀ i, ⟪e i,z⟫ = l i * ⟪e i,x⟫) : δ^2 * ‖x‖^2 ≤ ‖z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  refine le_of_tendsto_of_tendsto ((e.hasSum_inner_mul_inner x x).mul_left (δ^2))
    (e.hasSum_inner_mul_inner z z) (Eventually.of_forall fun s => Finset.sum_le_sum fun i _ => ?_)
  rw [real_inner_comm (e i) x,real_inner_comm (e i) z,hp,← sq,← sq,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_left₀ hd.le (hg i).le 2) (sq_nonneg _)

lemma test_bound (hg : g.Admissible) (hu : g.Solution h u) (hd : 0 < δ)
    (hm : Miss g h u δ) (ht : testOn g.Ω φ) :
    δ^2 * sqMass g.Ω φ ≤ sqMass g.Ω (g.P h u φ) := by
  obtain ⟨S⟩ := system_of_smooth hg hu.1 (hu.potential_smooth hg)
  obtain ⟨r⟩ := S.resolution
  obtain ⟨z,hz⟩ := encode (test_form S.dom.opened ⟨_,ht⟩)
  have he : TubeWeak.pot g h u 0 = g.potential h u := by ext; simp [TubeWeak.pot]
  have hv := TubeWeak.op_l2 S ht 0
  rw [he] at hv
  let v : Wall.H g.Ω := hv.toLp _
  have hv' : ⇑v =ᵐ[μ g.Ω] g.P h u φ := hv.coeFn_toLp
  rw [← sq_eq hv',← sq_eq (show ⇑(J g.Ω z) =ᵐ[μ g.Ω] φ from hz.val)]
  refine parseval r.basis (l:=r.l) hd (fun i => ?_) (fun i => ?_)
  · rw [← r.level]
    exact hm _ (by omega)
  have e := TubeWeak.green S (represents (r.vec i)) hz ht 0
  rw [r.eigen,r.mass,he,zero_add] at e
  rw [← r.mass,inner_eq (represents _).val hv',r.mass]
  change TubeWeak.eval g h (g.potential h u) (rep (r.vec i)).1 φ = _
  rw [← e]
  ring

end Tangential.WindowTest
