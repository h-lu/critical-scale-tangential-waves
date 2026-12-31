module
public import Proofs.PairLimit.Read

/-! A pair of solutions satisfies a homogeneous Neumann equation with the averaged potential. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight ForcedLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}

variable {D₀ : Field} {d C : ℝ}

open Wall ModeSize ModeDecay ModePeak
open _root_.Tangential.Geometry

lemma homogeneous (hg : g.Admissible) (hu : g.Solution h u) (hv : g.Solution h v)
    (A : ℝ → Field) :
    Homogeneous g h (midpot g h u v) (deficit A h u - deficit A h v) := by
  rw [deficit_eq,deficit_eq,← smul_sub,sub_sub_sub_cancel_left]
  have e := domain hg
  have hs := classical_sub hv.2.1 hu.2.1
  have hn := e.neumann_sub hv.2.1 hu.2.1 hv.2.2.1 hu.2.2.1
  refine ⟨((hv.smooth hg).sub (hu.smooth hg)).const_smul h⁻¹,e.neumann_mul _ hs hn,
    fun x hx => ?_⟩
  have hp := hg.isOpen.mem_nhds hx
  have hh := hu.1
  rw [TubeLap.op,lap_smul,Pi.smul_apply,lap_sub (hv.2.1.2.contDiffAt hp) (hu.2.1.2.contDiffAt hp)]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,midpot,Geometry.potential]
  field_simp
  linarith only [hu.2.2.2 x hx,hv.2.2.2 x hx]

lemma average_walls (hu : Walls g h (TubeWeak.pot g h u 0) d C)
    (hv : Walls g h (TubeWeak.pot g h v 0) d C) :
    Walls g h (midpot g h u v) d C := by
  constructor
  · intro x hx
    have h₁ := hu.lower x hx
    have h₂ := hv.lower x hx
    simp only [TubeWeak.pot,sub_zero] at h₁ h₂
    rw [midpot]
    linarith only [h₁,h₂]
  · intro p hp
    have h₁ := hu.upper p hp
    have h₂ := hv.upper p hp
    simp only [TubeWeak.pot,sub_zero] at h₁ h₂
    rw [midpot,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
    exact (abs_add_le ..).trans (by linarith only [h₁,h₂])

lemma trial (hg : g.Admissible) (hh : 0 < h) (hm : Homogeneous g h v f)
    (hx : ∃ x ∈ g.Ω, f x ≠ 0) (hv : Walls g h v d C)
    (ho : Outer g h f (margin g 1 L)) :
    Trial g h v f d C 1 L (L*g.ell) h := by
  obtain ⟨p,_,he,_⟩ := attained hg hm.smooth
  have hn := (abs_nonneg _).trans_eq he
  refine ⟨hm.smooth,hx,hv,ho,fun x h' => ?_⟩
  rw [hm.eq x h',abs_zero]
  exact mul_nonneg hn (by positivity)

end Tangential.PairLimit
