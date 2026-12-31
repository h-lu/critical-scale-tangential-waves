module
public import Proofs.CapLimit.Frozen
public import Proofs.ModeCompact.Limit

/-! A nonzero bounded classical solution of the exact frozen equation with converging first derivatives. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ} {w : ℕ → View d a D}

namespace Limit
variable (H : Limit w s y I α)
include H

lemma bounded : Limited (fun j => (w j).v) := by
  intro K hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [H.radius.eventually (eventually_ge_atTop C)] with j hj x hx
  exact (w j).sup x (le_trans (by simpa using hC x hx) hj)

lemma rhs : Limited (fun j => lap (w j).v) := by
  intro K hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  have hD := H.positive
  refine ⟨2*(D*(1+|B|))+1,by positivity,?_⟩
  filter_upwards [H.radius.eventually (eventually_ge_atTop C)] with j hj x hx
  refine ((w j).lap_bound x (le_trans (by simpa using hC x hx) hj)).trans ?_
  have hh : |x.1| ≤ |B| := (show |x.1| ≤ B by simpa using hB x hx).trans (le_abs_self _)
  gcongr

theorem compact :
    ∃ (σ : ℕ → ℕ) (f : Field), StrictMono σ ∧ ModeCompact.First (fun j => (w (σ j)).v) f ∧
      (BoundedField f ∧ ContDiff ℝ 2 f ∧ ∀ x, -lap f x + CylNear.frozen g c 1 y I α x*f x = 0) ∧
      1/2 ≤ |f (s,0)| := by
  obtain ⟨σ,f,hσ,hc,hf⟩ := Wall.Blowup.extract (fun j => c2 (w j).reg) H.bounded H.rhs
  have hv := ModeCompact.first (fun j => c2 (w (σ j)).reg)
    (H.bounded.subseq hσ.tendsto_atTop) (H.rhs.subseq hσ.tendsto_atTop) hf
  have hG : ContDiff ℝ ∞ (fun x : Pt × ℝ => CylNear.frozen g c 1 y I α x.1*x.2) :=
    (H.smooth.comp contDiff_fst).mul contDiff_snd
  obtain ⟨hr,he⟩ := elliptic_limit (fun j => c2 (w (σ j)).reg)
    (H.bounded.subseq hσ.tendsto_atTop) (H.rhs.subseq hσ.tendsto_atTop) hc hv.value.point hG
    ((H.subseq hσ).lap_limit hv.value)
  refine ⟨σ,f,hσ,hv,⟨⟨2,fun p _ => le_of_tendsto (hv.value.point p).abs ?_⟩,hr,
    fun x => neg_add_eq_zero.mpr (he x)⟩,?_⟩
  · filter_upwards [(H.subseq hσ).radius.eventually (eventually_ge_atTop |p.2|)] with j hj
    exact (w (σ j)).sup p hj
  · exact ge_of_tendsto (hv.value (s,0) _
      ((H.subseq hσ).normal.prodMk_nhds tendsto_const_nhds)).abs
      (Eventually.of_forall fun j => (w (σ j)).peak)

end Limit

end Tangential.CapSample
