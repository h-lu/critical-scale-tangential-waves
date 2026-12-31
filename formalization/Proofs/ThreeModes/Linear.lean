module
public import Proofs.ModeSize.Mode

/-! The two Gaussian data and the differential operator of a linear combination. -/
@[expose] public noncomputable section
namespace Tangential.ThreeModes
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeSize ForcedPeak Reflection MomentSize
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H : Steps} {U F : Solutions}

variable {S : Wall.System g h u} {r : S.Resolution}
  {i : Fin 3 → ℕ} {w : Fin 3 → Field} {z : Fin 3 → ℝ} {ξ : Line} {y : ℝ}


lemma gaussian (b : Setup g h R) (hξ : GaussianCutoff ξ) (hf : Regular g f) (hv : Regular g v)
    (m k t : ℝ) : g.dataPair c ξ h (m • f + k • v) t =
      m • g.dataPair c ξ h f t + k • g.dataPair c ξ h v t := by
  have hr := TraceTurn.profile b hξ c
  have hs := (MomentSize.scalar b hr hf).smooth.differentiable (by simp) t
  have hw := (MomentSize.scalar b hr hv).smooth.differentiable (by simp) t
  let D := g.projected h (TraceTurn.window g c ξ h)
  have he : deriv (m • D f + k • D v) t = m * deriv (D f) t + k * deriv (D v) t :=
    ((hs.hasDerivAt.const_mul m).add (hw.hasDerivAt.const_mul k)).deriv
  unfold D at he
  ext1 <;> simp only [Geometry.dataPair,TraceTurn.gaussian b hξ,ModeTurns.project_linear b hr hf hv,
    he,Pi.add_apply,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
  ring

def lin (w : Fin 3 → Field) (z : Fin 3 → ℝ) := ∑ i, z i • w i

lemma lin_apply (w : Fin 3 → Field) (z : Fin 3 → ℝ) (x : Pt) :
    lin w z x = ∑ i, z i * w i x := by simp [lin,Finset.sum_apply]

lemma data_sum (b : Setup g h R) (hξ : GaussianCutoff ξ) (hw : ∀ i, Regular g (w i))
    (z : Fin 3 → ℝ) (y : ℝ) : g.dataPair c ξ h (lin w z) y =
      ∑ i, z i • g.dataPair c ξ h (w i) y := by
  rw [lin,Fin.sum_univ_three,Fin.sum_univ_three]
  have he := gaussian (c:=c) b hξ (((hw 0).smul (z 0)).add ((hw 1).smul (z 1))) (hw 2)
    1 (z 2) y
  rwa [one_smul,one_smul,gaussian b hξ (hw 0) (hw 1)] at he

lemma reg (hz : ∀ i, ContDiffOn ℝ ∞ (w i) g.closed) (z : Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (lin w z) g.closed := by
  rw [lin,Fin.sum_univ_three]
  exact (((hz 0).const_smul (z 0)).add ((hz 1).const_smul (z 1))).add ((hz 2).const_smul (z 2))

lemma op_sum (hg : g.Admissible) (hw : ∀ i, ContDiffOn ℝ ∞ (w i) g.closed)
    (z : Fin 3 → ℝ) (V : Field) (hx : x ∈ g.Ω) :
    TubeLap.op h V (lin w z) x = ∑ i, z i * TubeLap.op h V (w i) x := by
  have hc (i) : ContDiffAt ℝ 2 (z i • w i) x :=
    (((hw i).const_smul (z i)).of_le (by simp)).contDiffAt
      (mem_of_superset (hg.isOpen.mem_nhds hx) subset_closure)
  have hc' : ContDiffAt ℝ 2 (z 0 • w 0 + z 1 • w 1) x := (hc 0).add (hc 1)
  rw [lin,Fin.sum_univ_three,Fin.sum_univ_three,TubeLap.op,
    lap_add hc' (hc 2),lap_add (hc 0) (hc 1)]
  simp only [TubeLap.op,lap_smul,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

end Tangential.ThreeModes
