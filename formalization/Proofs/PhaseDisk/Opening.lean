module
public import Proofs.PhaseDisk.Radius

/-! The opening of the resonant pair is an analytic nonzero multiplier of the Cartesian vector. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDisk
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {b : Frame c c.LStar}
  {Z X : Pt} {j t α θ : ℝ} {x y : H c.LStar}

variable (b : Frame c c.LStar) (h : ActionData c F P)

lemma approach :
    Tendsto action (𝓝 (0:Pt)) (𝓝[≥] 0) := by
  have ht := (act_analytic 0).continuousAt.tendsto
  rw [act_zero] at ht
  exact tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall act⟩

lemma collapse {a : Line} (ha : AnalyticAt ℝ a 0) :
    Tendsto (fun Z => a (action Z) * √(2*action Z)) (𝓝 0) (𝓝 (0:ℝ)) := by
  have ht := approach.mono_right nhdsWithin_le_nhds
  simpa using (ha.continuousAt.tendsto.comp ht).mul (ht.const_mul 2).sqrt

include h in
theorem opening :
    Tendsto (fun Z => disk b Z - b.linePoint) (𝓝 0) (𝓝 0) ∧
    ∃ a : Line, AnalyticAt ℝ a 0 ∧ 0 < a 0 ∧ ∀ᶠ Z in 𝓝 (0:Pt),
      b.phaseCoeff 1 (disk b Z-b.linePoint) = a (action Z)*Z.1 ∧
      b.phaseCoeff (-1) (disk b Z-b.linePoint) = a (action Z)*Z.2 := by
  obtain ⟨g,a,hg,ha,hp,he⟩ := radial b h
  have hv := collapse ha
  have ht := approach.eventually he
  constructor
  · have h₀ := hv.smul (hg.analytic.continuousAt.tendsto.comp hv)
    rw [zero_smul] at h₀
    have hn := h₀.norm
    rw [norm_zero] at hn
    apply squeeze_zero_norm' _ hn
    filter_upwards [ht] with Z hz
    rw [disk,bound,hz,Frame.wavePoint,add_sub_cancel_left]
    exact le_rfl
  refine ⟨a,ha,hp,?_⟩
  filter_upwards [ht,hv.eventually hg.root] with Z hz hr
  let r := a (action Z) * √(2*action Z)
  have hc : b.phaseCoeff 1 (g r) = 1 := b.chart_phase hr (.inl rfl)
  have hs : b.phaseCoeff (-1) (g r) = 0 := (b.chart_phase hr (.inr rfl)).trans
    (ite_eq_right (by decide))
  have he' : disk b Z - b.linePoint = r • turn b (angle Z) (g r) := by
    rw [disk,hz,Frame.wavePoint,turn,map_add,b.act_linePoint,map_smul,add_sub_cancel_left]
  have h₁ : √(2*action Z) * cos (angle Z) = Z.1 := congrArg Prod.fst (represent Z)
  have h₂ : √(2*action Z) * sin (angle Z) = Z.2 := congrArg Prod.snd (represent Z)
  rw [he',map_smul,map_smul,left,right,hc,hs]
  simp only [smul_eq_mul,mul_one,mul_zero,sub_zero,zero_add,r,mul_assoc,h₁,h₂,and_self]

end Tangential.PhaseDisk
