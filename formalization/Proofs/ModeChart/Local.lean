module
public import Proofs.ModeCompact.Limit

/-! A Lipschitz inverse on nearby physical balls, with a fixed normal collar. -/
@[expose] public noncomputable section
namespace Tangential.ModeChart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModePeak Wall
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L D δ M K t s y S : ℝ} {p q x : Pt} {f V : Field}

def Lift (g : Geometry) (p x : Pt) (D : ℝ) :=
  ∃ q : Pt, chart g 1 q = x ∧ |q.2| ≤ g.r₀/2 ∧ dist q p ≤ D * dist x (chart g 1 p)

def Atlas (g : Geometry) (U : Set Pt) :=
  ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ p ∈ U, ∀ x, dist x (chart g 1 p) < δ → Lift g p x D

lemma local_inverse (hg : g.Admissible) (hp : |p.2| ≤ g.r₀/4) :
    ∃ U ∈ 𝓝 p, Atlas g U := by
  have h₀ := hg.tubular.1
  have ht : p ∈ cover g 1 := by
    change |1*p.2| < g.r₀
    rw [one_mul]; linarith
  have hm := matrix_injective hg one_pos (factor_pos hg ht)
  have ho := (LinearMap.injective_iff_surjective (f:=(matrix g 1 p).toLinearMap)).mp hm
  let A := ContinuousLinearEquiv.ofBijective (matrix g 1 p)
    (LinearMap.ker_eq_bot.mpr hm) (LinearMap.range_eq_top.mpr ho)
  have hd : HasFDerivAt (chart g 1) A.toContinuousLinearMap p := chart_deriv hg 1 p
  have hr : ContDiffAt ℝ ∞ (chart g 1) p := (chart_smooth hg 1).contDiffAt
  let e := hr.toOpenPartialHomeomorph (chart g 1) hd (by simp)
  have he : ⇑e = chart g 1 := hr.toOpenPartialHomeomorph_coe hd (by simp)
  have hs : p ∈ e.source := hr.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hv := e.map_source hs
  have hc : ContDiffAt ℝ ∞ e.symm (e p) :=
    e.contDiffAt_symm (f₀':=A) hv (by rw [e.left_inv hs,he];exact hd)
      (by rw [e.left_inv hs];exact hr)
  obtain ⟨B,U,hU,hB⟩ := (hc.of_le (m:=1) (by simp)).exists_lipschitzOnWith
  have hh : ∀ᶠ x in 𝓝 (e p), |(e.symm x).2| ≤ g.r₀/2 :=
    hc.continuousAt.snd.abs.eventually (ge_mem_nhds (by dsimp; rw [e.left_inv hs];linarith))
  obtain ⟨r,hR,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds hv)
    (inter_mem hU hh))
  have hn : ∀ᶠ q in 𝓝 p, dist (e q) (e p) < r/2 :=
    e.continuousAt hs (Metric.ball_mem_nhds _ (half_pos hR))
  refine ⟨_,inter_mem (e.open_source.mem_nhds hs) hn,r/2,(B:ℝ)+1,half_pos hR,by positivity,?_⟩
  intro q hq x hx
  unfold Lift
  rw [← he] at hx ⊢
  have hy : dist (e q) (e p) < r/2 := hq.2
  have hx' := hb (show x ∈ Metric.ball (e p) r from
    (dist_triangle _ (e q) _).trans_lt (by linarith))
  have hq' := hb (show e q ∈ Metric.ball (e p) r from hy.trans (half_lt_self hR))
  have hl := hB.dist_le_mul x hx'.2.1 (e q) hq'.2.1
  rw [e.left_inv hq.1] at hl
  exact ⟨e.symm x,e.right_inv hx'.1,hx'.2.2,hl.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) dist_nonneg)⟩

end Tangential.ModeChart
