module
public import Proofs.WaveParam.Regime

/-! Rapid forcing and polynomially controlled trial curves on the closed domain. -/
@[expose] public noncomputable section
namespace Tangential.WaveParam
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveResidual WaveOps WaveGerm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {f u : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

variable [CompactSpace (↥(closure g.Ω))]

lemma defect_smooth (z : Circuit d h 1 I n) (hr : ContDiffOn ℝ ∞ (g.Bh A h) g.closed) :
    ContDiff ℝ ∞ (fun t => pack g (defect d h I t)) := by
  have ht : Joint (trial d h I) := WaveTrial.smooth z
  have hl : Joint (fun t => lap (trial d h I t)) :=
    ContDiff.add ht.first.first ht.second.second
  have he : (fun t => pack g (defect d h I t)) = fun t =>
      (-(h^2)) • pack g (lap (trial d h I t)) + (2:ℝ) • (pack g (g.Bh A h) *
      pack g (trial d h I t)) - pack g (trial d h I t) * pack g (trial d h I t) := by
    funext t
    apply ContinuousMap.ext
    intro p
    rw [pack_at (defect_reg z hr t).continuousOn]
    simp only [ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      ContinuousMap.mul_apply,smul_eq_mul,
      pack_at hr.continuousOn,pack_at (ht.at_phase t).continuous.continuousOn,
      pack_at (hl.at_phase t).continuous.continuousOn,defect,Geometry.residual]
    ring
  have hu := packed_smooth (g:=g) ht
  rw [he]
  exact (((packed_smooth hl).const_smul _).add ((contDiff_const.mul hu).const_smul _)).sub (hu.mul hu)

lemma trial_jets (d : Built g c A I₀) (P : ℝ) :
    (run d P).Jets false (fun p t => pack g (trial d p.1 p.2 t)) := by
  intro n
  refine ⟨along.mpr (Eventually.of_forall fun _ _ _ z _ =>
    packed_smooth (WaveTrial.smooth z)),fun i _ => ?_⟩
  obtain ⟨C,hC,hb⟩ := trial_bound d i
  refine Regime.Rate.poly_iff.mpr ⟨0,C,hC,along.mpr ?_⟩
  filter_upwards [hb] with h hh I n z _ t
  have ht : Joint (trial d h I) := WaveTrial.smooth z
  rw [Real.rpow_zero,mul_one]
  refine (ContinuousMap.norm_le _ hC.le).mpr fun x => ?_
  rw [Real.norm_eq_abs,Regime.jet,packed_iterated (fun t => (ht.at_phase t).continuous.continuousOn)
    (packed_smooth ht)]
  exact hh I n z t x

lemma defect_jets (d : Built g c A I₀) (P : ℝ) :
    (run d P).Jets true (fun p t => pack g (defect d p.1 p.2 t)) := by
  intro n
  refine ⟨along.mpr ((upper_reg d).mono fun h hr _ _ z _ =>
    defect_smooth z hr),fun i _ => Regime.Rate.tiny_iff.mpr fun r => ?_⟩
  obtain ⟨C,hC,hb⟩ := WaveResidual.flat d i (max 1 r) (by positivity)
  apply Regime.Bound.weaken (r:=max 1 r) _ (le_max_right ..)
  refine ⟨C,hC,along.mpr ?_⟩
  filter_upwards [Wall.small_iff.mp hb,upper_reg d] with h hh hr I n z _ t
  have hh' := z.pos
  change ‖iteratedDeriv i (fun t => pack g (defect d h I t)) t‖ ≤ C*h^(max 1 r)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  rw [Real.norm_eq_abs,packed_iterated (fun t => (defect_reg z hr t).continuousOn)
    (defect_smooth z hr)]
  exact hh I n z t x

omit [CompactSpace (↥(closure g.Ω))] in
lemma radius_jets (d : Built g c A I₀) (hP : 0 < P) :
    (run d P).Jets false (fun p _ => (√(2*p.2))⁻¹) := by
  apply Regime.const_jet (run d P) (v:=fun p : Pt => (√(2*p.2))⁻¹)
  refine Regime.Rate.poly_iff.mpr ⟨-P,1,one_pos,along.mpr ?_⟩
  filter_upwards [Wall.Jet.small_one] with h hh I n z hi δ
  change ‖(√(2*I))⁻¹‖ ≤ 1*h^(-P)
  rw [one_mul,Real.rpow_neg hh.1.le,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos z.pos P) (radius hh hP hi) |>
    fun he => by simpa only [one_div] using he

end Tangential.WaveParam
