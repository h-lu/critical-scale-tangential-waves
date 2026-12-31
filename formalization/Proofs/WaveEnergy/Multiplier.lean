module
public import Proofs.WaveEnergy.Critical
public import Proofs.WaveGerm.Sqrt

/-! All phase derivatives of the normalized physical multiplier. -/
@[expose] public noncomputable section
namespace Tangential.WaveEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

open WaveGerm

lemma length_jets (d : Built g c A I₀) (hP : 0 < P) :
    (run d P).Jets false (fun p => WaveEquation.length d p.1 p.2) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  have hu : (run d P).Jets false (fun p => direction d p.1 p.2) :=
    (phase_jets d hP).map (includeC (Wall.domain d.geo))
  have hv : (run d P).Jets false (fun p t => sqMass g.Ω (psi d p.1 p.2 t)) := by
    apply (hu.pair (innerSL ℝ) hu).congr
    apply circuits
    intro h I n z hi t
    exact (real_inner_self_eq_norm_sq _).trans (sq_eq (direction_ae z t))
  apply hv.sqrt
  obtain ⟨a,ha,hb⟩ := WaveQuasi.mass d
  apply along.mpr
  filter_upwards [hb,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)]
    with h hh hs I n z hi δ
  exact Real.le_sqrt_of_sq_le ((show h^2 ≤ a*h from by
    rw [sq]; exact mul_le_mul_of_nonneg_right (le_of_lt hs) z.pos.le).trans (hh I n z δ))

lemma scalar_jets (d : Built g c A I₀) (hP : 0 < P) :
    (run d P).Jets true (fun p => WaveEquation.scalar d p.1 p.2) :=
  (((WaveParam.result d hP).1.map (WaveOps.scalar g.Ω)).pair
    (ContinuousLinearMap.mul ℝ ℝ) (length_jets d hP))

theorem multiplier (d : Built g c A I₀) (hP : 0 < P) (i : ℕ) :
    Flat fun e h => ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ δ,
      |iteratedDeriv i ((waves d).multiplierB g A h n I) δ| ≤ e := by
  intro m _
  obtain ⟨C,hC,hb⟩ := Regime.Rate.tiny_iff.mp ((scalar_jets d hP).bound i) m
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [along.mp hb,WaveEquation.data d hP] with h hh hz I n z hi δ
  rw [show (waves d).multiplierB g A h n I = WaveEquation.scalar d h I from
    funext (hz I n z hi).multiplier,← Real.norm_eq_abs]
  exact hh I n z hi δ

end Tangential.WaveEnergy
