module
public import Proofs.ModePeak.Window

/-! Uniform amplitude and source bounds after division by the value at the peak. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

variable {T : Line} {m t : ℝ}

lemma divide {x v A : ℝ} (hv : 0 < |v|) (he : |x| ≤ |v| * A) : |v⁻¹*x| ≤ A := by
  rw [abs_mul,abs_inv,inv_mul_le_iff₀ hv]
  exact he

namespace Peak
variable (b : Step g h) (e : Peak g h f a T m p)
include b e

lemma normalized (P : Wall.Layer.Patch g) :
    view P h (height g h f p)⁻¹ f (center h p) = 1 := by
  have he : point h (center h p) ∈ cover g h := by
    rw [location b.pos]
    exact core_mem b.geo e.inner p.1
  rw [view_eq P he,location b.pos]
  exact inv_mul_cancel₀ (abs_pos.mp e.positive)

lemma force (ha : 0 < a) (hL : 0 < L) (hK : 0 < K) (u : Scale T L)
    (hs : Source g h V f a K) (hz : rad2 (center h p) z ≤ 1) :
    |(height g h f p)⁻¹ * TubeLap.op h V f (chart g h (point h z))| ≤ K*exp (L*2+a) := by
  obtain ⟨h₁,h₂,h₃⟩ := e.disk b hz
  have hc : point h z ∈ cover g h := core_mem b.geo h₁ _
  apply divide e.positive
  apply (hs _ hc _ (mul_pos e.positive (exp_pos _)) (e.window_bound b ha hL u h₂)).trans
  rw [mul_comm K, mul_assoc, mul_assoc, mul_left_comm (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ e.positive.le
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply exp_le_exp.mpr
  dsimp only [point]
  linarith only [mul_le_mul_of_nonneg_left h₃ ha.le]

lemma bound (hc : 0 < c) (ha : 0 < a) (hL : 0 < L) (hK : 0 < K)
    (hd : 0 < d) (hN : 0 < N) (v : Coefficients g h d N) (u : Scale T L)
    (hs : Source g h V f a K) (hv : Walls g h V c C) (hf : ContDiffOn ℝ ∞ f g.closed) :
    |p.2| ≤ radius c C d N (exp (L+a)) (K*exp (L*2+a)) := by
  obtain ⟨P⟩ := Wall.Layer.patch_exists b.geo
  apply confined P b.pos hc hd hN (exp_pos _) (mul_pos hK (exp_pos _)) v hv hf (e.normalized b P)
  intro z hz
  have he : point h z ∈ cover g h := core_mem b.geo (e.disk b hz).1 _
  refine ⟨he,?_,e.force b ha hL hK u hs hz⟩
  rw [view_eq P he]
  exact (le_abs_self _).trans (divide e.positive (e.near b ha hL u hz))

end Peak

end Tangential.ModePeak
