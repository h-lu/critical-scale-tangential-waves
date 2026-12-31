module
public import Proofs.Jet.Taylor

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {δ : ℝ}

def scale : Family := fun h _ _ => h
def linearQ (g : Geometry) : Sheet := fun y z => dot2 (grad g.q (g.γ y)) z
def forcing0 (g : Geometry) : Sheet := -(linearQ g * linearQ g)

lemma expands_scale (n : ℕ) : Expands δ n scale := by
  have h1 : Nice (1:Sheet) := ⟨fun _ => contDiff_const,1,one_pos,0,by simp [Major]⟩
  suffices h : Expands δ (n+1) scale from h.prev
  refine ⟨0,Nice.zero,(Expands.constant h1).congr ?_⟩
  filter_upwards [small_one] with h hh y z _
  simp [step_val,scale,fixed,hh.1.ne']

namespace Chart
variable (b : Chart g)
def Q := step (read g b.q) 0
def P := read g (lap b.p)
def forcing := -(b.Q * b.Q) - scale*b.P

lemma Q_val (h y : ℝ) (z : Pt) : b.Q h y z = b.q (Blowup.move (g.γ y) h z) / h := by
  simp [Q,step_val,read,ray]

lemma at_curve (y : ℝ) : g.γ y ∈ b.O := by
  simpa [Blowup.move] using b.ok y 0 (0:Pt) le_rfl (by simpa using b.positive.le)

lemma q_reg : ContDiff ℝ ∞ b.q := (b.mul_smooth b.geo.smooth_q).smooth
lemma p_reg : ContDiff ℝ ∞ (lap b.p) := Layer.Model.lap_reg (b.mul_smooth b.geo.smooth_p).smooth

lemma Q_series (n : ℕ) : Expands b.δ n b.Q := by
  apply ((b.expands b.q_reg (n+1)).head (f:=0) b.positive ?_).2
  intro y z
  have hh := (ray_smooth b.q_reg (g.γ y) z).continuous.continuousWithinAt
    (s:=Ioi (0:ℝ)) (x:=0)
  rw [ContinuousWithinAt] at hh
  change Tendsto (ray _ _ _) _ _ at hh
  simpa [ray,Blowup.move,b.q_eq (b.at_curve y),b.geo.vanishes,read] using! hh

lemma Q_limit (y : ℝ) (z : Pt) :
    Tendsto (fun h => b.Q h y z) (𝓝[>] 0) (𝓝 (linearQ g y z)) := by
  have he : HasDerivAt (ray b.q (g.γ y) z) (linearQ g y z) 0 := by
    have hm : HasDerivAt (fun t : ℝ => Blowup.move (g.γ y) t z) z 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add (g.γ y)
    have ht := (b.q_reg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hm
    simp only [Blowup.move,zero_smul,add_zero] at ht
    erw [(b.identity g.q (b.at_curve y)).fderiv_eq,Wall.gradient_apply
      ((b.geo.frame.q_at (b.geo.mem y)).differentiableAt (by simp))] at ht
    exact ht
  have hx := (hasDerivAt_iff_tendsto_slope_zero.mp he).mono_left (nhdsGT_le_nhdsNE 0)
  simpa [slope_def_field,ray,Blowup.move,b.q_eq (b.at_curve y),b.geo.vanishes,Q_val,
    div_eq_inv_mul,smul_eq_mul] using hx

lemma source (n : ℕ) : Expands b.δ n (step b.forcing (forcing0 g)) := by
  have hk := b.Q_series (n+1)
  have ht := b.expands b.p_reg (n+1)
  refine (((hk.mul hk).neg.sub ((expands_scale _).mul ht)).head b.positive ?_).2
  intro y z
  have hl := b.Q_limit y z
  have hp : Tendsto (fun h => b.P h y z) (𝓝[>] 0) (𝓝 (b.P 0 y z)) :=
    (ray_smooth b.p_reg (g.γ y) z).continuous.continuousWithinAt
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_mul,sub_zero] using! (hl.mul hl).neg.sub (hh.mul hp)

end Chart

end Tangential.Wall.Jet
