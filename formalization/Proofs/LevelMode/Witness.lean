module
public import Proofs.LevelMode.Limit

/-! Construction of a nontrivial frozen field of nonpositive energy from unweighted peaks. -/
@[expose] public noncomputable section
namespace Tangential.LevelMode
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelAxis
open TubeWeak TubeSource ModeDecay ModePeak
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a B K d C L : ℝ} {R f u : Field} {v : Jet}
  {A : ℝ → Field} {H E : Steps} {U F R₀ : Solutions}

open ModeAxis ModeCompact ModeScale ModeWindow ModeIntegral Wall.Blowup
variable {r V W φ G₀ : Field} {ρ y s : ℝ} {Y Z : Steps} {Q : ℕ → Pt} {G : Solutions}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds 1} {N : ℕ → ℕ}

def Possible (c : Cells) := ∃ W R f k q, Frozen c W R f k q

lemma size (e : Peaks g H F G b (fun _ => 0) (fun _ => 0) Q) (hρ : 0 < ρ)
    (ht : Tendsto H atTop (𝓝[>] 0)) (hf : First (ModeWindow.normalized P H F Q) f) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ p, |dilate f ρ⁻¹ p| ≤ C*exp (-a*|p.1|) := by
  refine ⟨b.a*ρ⁻¹,exp (b.a*b.B),mul_pos b.apos (inv_pos.mpr hρ),exp_pos _,fun p => ?_⟩
  have hh := e.limit_le P (D:=fun _ => 0) ht hf (ρ⁻¹*p.1,ρ⁻¹*p.2)
    (tendsto_const_nhds (x:=0)) (Eventually.of_forall fun _ => by simp [cost])
  rw [← exp_add]
  refine hh.trans_eq (congrArg exp ?_)
  rw [abs_mul,abs_of_pos (inv_pos.mpr hρ)]
  ring

lemma witness (P : Wall.Layer.Patch g) {D : ℕ → Jet}
    (d₀ : TubeLimit.Center g H (base Q) y) (hρ : 0 < ρ)
    (e : Peaks g H F G b (fun _ => 0) (fun _ => 0) Q)
    (m : ∀ n, ClassicalMode g (H n) (R₀ n) (G n) 0 (D n,-D n) (F n))
    (ht : Tests g ρ H (base Q) G R₀ (shift c W ρ a) R)
    (hf : First (ModeWindow.normalized P H F Q) f) (hs : Tendsto (fun n => (Q n).2) atTop (𝓝 s))
    (hc : c.Planar) (hw : Matched (c.U W)) (hr : Direction c W R) (ha : a ≤ 0) :
    Possible c := by
  let f₀ := dilate f ρ⁻¹
  have hj : First (waves P ρ H (base Q) (inverse g H F Q) F) f₀ :=
    dilate_first hf (fun n => ((e.samples n).window_smooth P).differentiable (by simp)) ρ
  obtain ⟨q,hq,hk⟩ := scalar_force P d₀ hρ e.samples m ht hj
  have hn : f₀ ≠ 0 := by
    intro hz
    have hh := congrFun hz (ρ*s,0)
    unfold f₀ at hh
    rw [dilate,inv_mul_cancel_left₀ hρ.ne',mul_zero,e.nonzero P hs hf] at hh
    exact one_ne_zero hh
  refine ⟨W,R,f₀,-((ρ^2)⁻¹*a),q,hc,hw,hr,hn,⟨_,mul_pos (half_pos b.apos) (inv_pos.mpr hρ),
    ModeWeak.member hj.regular (ModeIntegral.strip P d₀.small hρ e.samples hj)⟩,
    size e hρ d₀.small hf,perpendicular P d₀ hρ e.samples m ht hj,
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha),hq,?_⟩
  intro φ hφ hφ'
  have he := ModeWeak.residual P d₀ hρ e.samples m ht (tendsto_const_nhds (x:=(0:ℝ))) hj
  have hh := weak_one (smooth_waves P e.samples ρ)
    (fun n => ModeScale.metric_smooth d₀.geo ρ (H n) (base Q n))
    (fun _ _ h => metric_limit d₀ ρ h) hj he hφ hφ'
  simpa only [shift,one_mul,hk,sub_eq_add_neg,neg_zero,add_zero] using hh

end Tangential.LevelMode
