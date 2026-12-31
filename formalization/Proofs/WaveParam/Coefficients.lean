module
public import Proofs.WaveParam.Inputs

/-! All phase derivatives of the potential and the actual phase field have at most power growth. -/
@[expose] public noncomputable section
namespace Tangential.WaveParam
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveResidual WaveOps WaveGerm

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {f u : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

variable [CompactSpace (↥(closure g.Ω))]

lemma phase_jets (d : Built g c A I₀) (hP : 0 < P) :
    (run d P).Jets false (fun p t => pack g (psi d p.1 p.2 t)) := by
  have hs := (radius_jets d hP).pair (ContinuousLinearMap.lsmul ℝ ℝ)
    (trial_jets d P).next
  apply hs.congr
  apply along.mpr
  refine Eventually.of_forall fun h I n z hi t => ?_
  have hp := (Real.rpow_pos_of_pos z.pos P).trans_le hi
  have ht : Joint (trial d h I) := WaveTrial.smooth z
  have hd : phaseDeriv (trial d h I) t = √(2*I) • psi d h I t :=
    funext fun x => (phase_derivative z t x).deriv
  change (√(2*I))⁻¹ • deriv (fun t => pack g (trial d h I t)) t = pack g (psi d h I t)
  rw [(packed_deriv ht t).deriv]
  apply ContinuousMap.ext
  intro p
  rw [ContinuousMap.smul_apply,smul_eq_mul,pack_at (ht.next.at_phase t).continuous.continuousOn,
    pack_at (phase_test z t).1.continuous.continuousOn,hd,Pi.smul_apply,smul_eq_mul,
    inv_mul_cancel_left₀ (sqrt_pos.mpr (by positivity : 0 < 2*I)).ne']

omit [CompactSpace (↥(closure g.Ω))] in
lemma constant_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Pt → ℝ → E}
    (hY : (run d P).Jets false Y) (δ : ℝ) :
    (run d P).Jets false (fun p _ => Y p δ) := by
  obtain ⟨r,C,hC,hb⟩ := hY.base.exists
  exact Regime.const_jet (run d P) (v:=fun p => Y p δ)
    (Regime.Rate.poly_iff.mpr ⟨r,C,hC,hb.mono fun p hp _ => hp δ⟩)

omit [CompactSpace (↥(closure g.Ω))] in
lemma potential_cont (hv : Guard d h I δ C) :
    ContinuousOn (potential d h I δ) g.closed :=
  (continuousOn_const.mul (hv.reg.continuousOn.sub d.geo.2.2.2.2.1.continuousOn)).div_const _

lemma potential_base (d : Built g c A I₀) (P : ℝ) :
    (run d P).Jets false (fun p _ => pack g (potential d p.1 p.2 0)) := by
  obtain ⟨C,hC,hg⟩ := guards d
  apply Regime.const_jet (run d P) (v:=fun p => pack g (potential d p.1 p.2 0))
  refine Regime.Rate.poly_iff.mpr ⟨-1,C,hC,along.mpr ?_⟩
  filter_upwards [hg] with h hv I n z _ t
  have hu := hv I n z 0
  change ‖pack g (potential d h I 0)‖ ≤ C*h^(-1:ℝ)
  rw [Real.rpow_neg_one,← div_eq_mul_inv]
  refine (ContinuousMap.norm_le _ (div_pos hC z.pos).le).mpr fun x => ?_
  rw [Real.norm_eq_abs,pack_at (potential_cont hu)]
  have hh := hu.size x x.2
  exact abs_le.mpr ⟨(neg_le_neg (le_div_self hC.le z.pos z.valid.2.1)).trans hh.1,hh.2⟩

lemma potential_jets (d : Built g c A I₀) (P : ℝ) :
    (run d P).Jets false (fun p t => pack g (potential d p.1 p.2 t)) := by
  have ht := trial_jets d P
  have hh := ((constant_slice ht 0).sub ht).map
    ((2:ℝ) • ContinuousLinearMap.id ℝ (Wall.Space g.Ω))
  apply ((potential_base d P).add hh).congr
  obtain ⟨C,_,hg⟩ := guards d
  apply along.mpr
  filter_upwards [hg] with h hv I n z _ t
  change pack g (potential d h I 0) + (2:ℝ) •
    (pack g (trial d h I 0) - pack g (trial d h I t)) = pack g (potential d h I t)
  apply ContinuousMap.ext
  intro x
  rw [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
    pack_at (potential_cont (hv I n z 0)),pack_at (potential_cont (hv I n z t)),
    pack_at (WaveTrial.test z 0).1.continuous.continuousOn,
    pack_at (WaveTrial.test z t).1.continuous.continuousOn,physical_eq d z.pos,
    physical_eq d z.pos,smul_eq_mul]
  ring

end Tangential.WaveParam
