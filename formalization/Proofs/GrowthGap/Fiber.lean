module
public import Proofs.GrowthGap.Normal

/-! A strong local inequality on each normal fibre where the cell and axis errors are small. -/
@[expose] public noncomputable section
namespace Tangential.GrowthGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis MovingTest GrowthWeight Transverse LiftGap

variable {c : Cells} {W R : Field} {b d ε z : ℝ} {v : Jet}

def fiber (v : Jet) (z : ℝ) : LineJet :=
  (fun s => v.1 (s,z),fun s => v.2.1 (s,z))

def Remote (c : Cells) (W R : Field) (d z : ℝ) :=
  ∀ v, LineDomain univ (fiber v z) → proj R v.1 z = 0 →
    Integrable (fun s => E (potential c W) v (s,z)) →
    d * size v.1 z^2 + 4*proj (dy R) v.1 z ^ 2 ≤ ∫ s, E (potential c W) v (s,z)

lemma fiber_cost (hc : c.Lines) (hu : LineDomain univ (fiber v z))
    (hp : ∀ s, c.normalized W (s,z) ≤ ε)
    (hi : Integrable (fun s => E (potential c W) v (s,z))) :
    lineQ univ c.V (fiber v z) - 2*ε*size v.1 z^2 ≤ ∫ s, E (potential c W) v (s,z) := by
  have ha := Rank.weighted hu
  have hb := ha.dsq.add (ha.pot hc)
  have hh := ha.sq.const_mul (2*ε)
  rw [lineQ,Measure.restrict_univ,size_sq,← integral_const_mul]
  erw [← integral_sub hb hh]
  refine integral_mono (hb.sub hh) hi fun s => ?_
  simp only [fiber,E,potential,Pi.add_apply]
  linarith only [sq_nonneg (v.2.2 (s,z)),mul_le_mul_of_nonneg_right (hp s)
    (sq_nonneg (v.1 (s,z)))]

theorem fiber_gap (hc : c.Lines) (hs : Separated c c.upper c.φplus (c.μ^2) b)
    (hr : Good R) (hd : d + (b+1)*ε^2 + 4*ε^2 + 2*ε ≤ b)
    (hp : ∀ s, c.normalized W (s,z) ≤ ε)
    (hx : size (R - liftLine (axis c c.φplus)) z ≤ ε)
    (hy : size (dy R) z ≤ ε) : Remote c W R d z := by
  intro v hv ho hi
  have hn := normal hc hs hv
  have hf : MemLp (fun s => v.1 (s,z)) 2 := (Rank.weighted hv).mass
  have hk := leakage hc hf (hr.slice z) ho hx
  have ht : proj (dy R) v.1 z ^ 2 ≤ ε^2 * size v.1 z ^ 2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((proj_bound (hr.y.slice z) hf).trans
      (mul_le_mul_of_nonneg_right hy (size_nonneg _ _))) 2
  have he : lineMass univ (fiber v z) = size v.1 z^2 := by
    rw [lineMass,Measure.restrict_univ,size_sq]; rfl
  rw [he] at hn
  change b * size v.1 z ^ 2 - (b+1) * (∫ s, axis c c.φplus s * v.1 (s,z))^2 ≤ _ at hn
  linarith only [hn,mul_le_mul_of_nonneg_left hk (show 0 ≤ b+1 by linarith [hs.1]),
    ht,mul_le_mul_of_nonneg_right hd (sq_nonneg (size v.1 z)),fiber_cost hc hv hp hi]

lemma margin (hd : d < b) : ∃ ε > 0, d + (b+1)*ε^2 + 4*ε^2 + 2*ε ≤ b := by
  have hc : Continuous (fun u : ℝ => d + (b+1)*u^2 + 4*u^2 + 2*u) := by fun_prop
  have ht := (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (ge_mem_nhds
    (by simpa using hd : d + (b+1)*0^2 + 4*0^2 + 2*0 < b))
  exact ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and ht).exists

end Tangential.GrowthGap

