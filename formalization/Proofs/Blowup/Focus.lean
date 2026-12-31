module
public import Proofs.Blowup.Zoom

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- Sequence of centers approaching a point of the crossing. The bounded
scaled offset is measured by q at the centers. -/
structure Focus (g : Geometry) (H : ℕ → ℝ) (X : ℕ → Pt) (y t : ℝ) : Prop where
  geo : g.Admissible
  pos : ∀ n, 0 < H n
  small : Tendsto H atTop (𝓝[>] 0)
  center : Tendsto X atTop (𝓝 (g.γ y))
  offset : Tendsto (fun n => g.q (X n)/H n) atTop (𝓝 t)

variable {g : Geometry} {H : ℕ → ℝ} {X : ℕ → Pt} {y t : ℝ}

def affine (g : Geometry) (y t : ℝ) : Field :=
  fun z => t + dot2 (grad g.q (g.γ y)) z

lemma affine_smooth (g : Geometry) (y t : ℝ) : ContDiff ℝ ∞ (affine g y t) := by
  unfold affine dot2
  fun_prop

namespace Focus
variable (b : Focus g H X y t)
include b

lemma subseq {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop) : Focus g (H ∘ σ) (X ∘ σ) y t :=
  ⟨b.geo,fun _ => b.pos _,b.small.comp hs,b.center.comp hs,b.offset.comp hs⟩

lemma zero : Tendsto H atTop (𝓝 0) := b.small.mono_right nhdsWithin_le_nhds

lemma moves (z : Pt) : Tendsto (fun n => move (X n) (H n) z) atTop (𝓝 (g.γ y)) := by
  simpa [move] using b.center.add (b.zero.smul_const z)

lemma moves_uniform {K : Set Pt} (hc : IsCompact K) {U : Set Pt} (hu : U ∈ 𝓝 (g.γ y)) :
    ∀ᶠ n in atTop, ∀ z ∈ K, move (X n) (H n) z ∈ U := by
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hu
  have ht : Tendsto (fun n => dist (X n) (g.γ y) + H n*D) atTop (𝓝 0) := by
    simpa using (b.center.dist (tendsto_const_nhds (x:=g.γ y))).add (b.zero.mul_const D)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn z hz
  apply hd
  refine Metric.mem_ball.mpr ((dist_triangle _ (X n) _).trans_lt ?_)
  have he : dist (move (X n) (H n) z) (X n) ≤ H n*D := by
    rw [move,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (b.pos n)]
    exact mul_le_mul_of_nonneg_left (hD _ hz) (b.pos n).le
  change dist (X n) (g.γ y) + H n*D < δ at hn
  linarith only [he,hn]

lemma tube_nhds : Layer.tubeSet g ∈ 𝓝 (g.γ y) := by
  have ht : g.distCurve (g.γ y) < g.r₀ :=
    (Decay.distance_zero b.geo (b.geo.gamma y)).trans_lt b.geo.tubular.1
  exact inter_mem (mem_of_superset (b.geo.isOpen.mem_nhds (b.geo.mem y)) subset_closure)
    ((Decay.distance_cont b.geo).continuousAt (ge_mem_nhds ht))

lemma q_limit (z : Pt) :
    Tendsto (fun n => g.q (move (X n) (H n) z)/H n) atTop (𝓝 (affine g y t z)) := by
  obtain ⟨d⟩ := Layer.patch_exists b.geo
  have hq := (d.mul_smooth d.geo.smooth_q).smooth
  have he := tangent_limit hq b.center b.small b.pos z
  have hn := d.identity g.q (d.band ⟨subset_closure (b.geo.mem y),
    (Decay.distance_zero b.geo (b.geo.gamma y)).trans_le b.geo.tubular.1.le⟩)
  rw [hn.fderiv_eq,Wall.gradient_apply
    ((b.geo.frame.q_at (b.geo.mem y)).differentiableAt (by simp))] at he
  refine (b.offset.add he).congr' ?_
  filter_upwards [b.center.eventually hn,(b.moves z).eventually hn] with n hx hz
  rw [hx,hz]
  ring

end Focus

end Tangential.Wall.Blowup
