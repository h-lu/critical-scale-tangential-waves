module
public import Proofs.Barrier.Estimates

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Tangential.Geometry
variable {S : Set Pt} {u w : Field} {g : Geometry} {h : ℝ} {A : ℝ → Field}

lemma classical_mul (r : ℝ) (hu : Classical S u) : Classical S (r • u) :=
  ⟨hu.1.const_smul r,hu.2.const_smul r⟩

lemma Domain.neumann_mul (d : Domain S) (r : ℝ) (hu : Classical S u)
    (hn : Neumann S u) : Neumann S (r • u) := by
  intro x hx f hf
  have hd := (hu.1.differentiableOn (by simp) _ hx.1).hasFDerivWithinAt.const_smul r
  erw [hd.fderivWithin (d.unique _ hx.1),smul_apply,hn _ hx f hf,smul_zero]

lemma deficit_eq (A : ℝ → Field) (h : ℝ) (u : Field) :
    deficit A h u = h⁻¹ • (A h-u) := by
  ext x
  simp [deficit,div_eq_inv_mul]

lemma deficit_recover (hh : 0 < h) (A : ℝ → Field) (w : Field) :
    deficit A h (recover A h w) = w := by
  rw [deficit_eq,recover,sub_sub_cancel,inv_smul_smul₀ hh.ne']

lemma recover_deficit (hh : 0 < h) (A : ℝ → Field) (u : Field) :
    recover A h (deficit A h u) = u := by
  rw [deficit_eq,recover,smul_inv_smul₀ hh.ne',sub_sub_cancel]

lemma recover_iff (hg : g.Admissible) (ha : g.Solution h (A h)) (hw : Classical g.Ω w)
    (hn : Neumann g.Ω w) :
    g.DeficitSolution A h w ↔ g.Solution h (recover A h w) := by
  have d := domain hg
  have hh := ha.1
  have hc := classical_mul h hw
  have ht := d.neumann_sub ha.2.1 hc ha.2.2.1 (d.neumann_mul h hw hn)
  have he (x) (hx : x ∈ g.Ω) :
      -(h^3) * lap (recover A h w) x + (recover A h w x - g.p x)^2 - g.q x^2 =
        -h^2 * g.residual A h w x := by
    have hp := d.opened.mem_nhds hx
    rw [recover,lap_sub (ha.2.1.2.contDiffAt hp) (hc.2.contDiffAt hp),lap_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Geometry.residual,Bh]
    field_simp
    linarith only [ha.2.2.2 x hx]
  constructor
  · intro hsol
    exact ⟨hh,classical_sub ha.2.1 hc,ht,fun x hx => by
      rw [he x hx,hsol.2.2.2 x hx,mul_zero]⟩
  intro hsol
  refine ⟨hh,hw,hn,fun x hx => ?_⟩
  have hz := hsol.2.2.2 x hx
  rw [he x hx] at hz
  exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hh.ne'))

lemma deficit_solution (hg : g.Admissible) (ha : g.Solution h (A h)) (hu : g.Solution h u) :
    g.DeficitSolution A h (deficit A h u) := by
  have d := domain hg
  have hc := classical_sub ha.2.1 hu.2.1
  have hn := d.neumann_sub ha.2.1 hu.2.1 ha.2.2.1 hu.2.2.1
  apply (recover_iff hg ha (by rw [deficit_eq]; exact classical_mul _ hc)
    (by rw [deficit_eq]; exact d.neumann_mul _ hc hn)).mpr
  rwa [recover_deficit ha.1]

theorem deficit_iff (hg : g.Admissible) (ha : g.Solution h (A h)) (w : Field) :
    g.DeficitSolution A h w ↔ g.Solution h (recover A h w) := by
  refine ⟨fun hw => (recover_iff hg ha hw.2.1 hw.2.2.1).mp hw,fun hu => ?_⟩
  simpa only [deficit_recover ha.1] using deficit_solution hg ha hu

end Tangential.Wall
