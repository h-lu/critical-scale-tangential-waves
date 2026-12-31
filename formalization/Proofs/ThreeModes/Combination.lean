module
public import Proofs.ThreeModes.Linear

/-! Cancellation of both Gaussian coordinates with coefficients bounded by the mass norm. -/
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


lemma coefficient (hi : Function.Injective i)
    (hw : ∀ j, Rep (r.vec (i j)) (jet (w j))) (z : Fin 3 → ℝ) (j : Fin 3) :
    |z j| ≤ l2Norm g.Ω (lin w z) := by
  let x := r.combine i Finset.univ z
  have hx : Rep x (∑ j, z j • jet (w j)) :=
    Rep.sum _ (fun j _ => (hw j).smul _)
  have ht : ‖J g.Ω x‖^2 = sqMass g.Ω (lin w z) := by
    simpa only [Prod.fst_sum,Prod.smul_fst,jet,lin] using hx.mass
  rw [l2Norm,← ht,sqrt_sq (norm_nonneg _)]
  have he : ⟪r.basis (i j),J g.Ω x⟫ = z j :=
    r.coef_combine hi z (Finset.mem_univ j)
  exact (congrArg abs he.symm).trans_le
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [r.basis.orthonormal.1,one_mul]))

lemma lin_nonzero (hi : Function.Injective i)
    (hw : ∀ j, Rep (r.vec (i j)) (jet (w j))) (hz : z ≠ 0) :
    ∃ x ∈ g.Ω, lin w z x ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  have hp := (abs_pos.mpr (show z j ≠ 0 from hj)).trans_le (coefficient hi hw z j)
  apply nonzero_of_pos
  rw [← ModeSize.mass_sq g]
  exact sq_pos_of_pos hp

structure Packet (g : Geometry) (h : ℝ) (u : Field) (l : Fin 3 → ℝ)
    (w : Fin 3 → Field) : Prop where
  modes : ∀ j, g.Mode h u (l j) (w j)
  smooth : ∀ j, Homogeneous g h (TubeWeak.pot g h u (l j)) (w j)
  unit : ∀ j, l2Norm g.Ω (w j) = 1
  coeff : ∀ z j, |z j| ≤ l2Norm g.Ω (lin w z)
  nonzero : ∀ z, z ≠ 0 → ∃ x ∈ g.Ω, lin w z x ≠ 0

lemma packet (r : S.Resolution) (hi : Function.Injective i) :
    ∃ w, Packet g h u (r.l ∘ i) w := by
  choose w hw hv using fun j => r.mode (i j)
  exact ⟨w,hw,fun j => homogeneous (r.eigen _) (hv j) (hw j),
    fun j => ModeSize.normalized (hv j),coefficient hi hv,fun _ => lin_nonzero hi hv⟩

namespace Packet
variable {l : Fin 3 → ℝ} (e : Packet g h u l w)
include e

lemma regular (j : Fin 3) : ContDiffOn ℝ ∞ (w j) g.closed := (e.smooth j).smooth

lemma cancel (b : Setup g h R) (hξ : GaussianCutoff ξ) (y : ℝ) (c : Cells) :
    ∃ z : Fin 3 → ℝ, z ≠ 0 ∧ g.dataPair c ξ h (lin w z) y = 0 := by
  obtain ⟨z,hz,he⟩ := ModeTurns.cancel_pair (fun j => g.dataPair c ξ h (w j) y)
  exact ⟨z,hz,(data_sum b hξ (fun j => Regular.closed b.geo (e.regular j)) z y).trans he⟩

end Packet

end Tangential.ThreeModes
