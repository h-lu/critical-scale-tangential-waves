module
public import Proofs.WaveCut.Maps

/-! Local comparison of shifted energy densities in both directions. -/
@[expose] public noncomputable section
namespace Tangential.WaveCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {k : ℕ} {m θ : ℝ}


def pcost (h : ℝ) (V : Field) (l : ℝ) (f : Field) (x : Pt) :=
  h^2 * (dx f x^2 + dy f x^2) + (V x - l)*f x^2

def ccost (M V : Field) (l : ℝ) (f : Field) (x : Pt) := M x * cost M V l f x

lemma read_cost (hg : g.Admissible) (hx : x ∈ WaveTube.strip g h) (hf : ContDiffOn ℝ ∞ f g.Ω)
    (V : Field) (l : ℝ) :
    pcost h V l f (place g h x) = cost (jac g h) (read g h V) l (read g h f) x := by
  rw [cost,gradient hg hx ((hf.contDiffAt (hg.isOpen.mem_nhds (inside hg hx))).differentiableAt
    (by simp))]
  rfl

lemma pcost_zero (hz : f =ᶠ[𝓝 x] fun _ => 0) (h : ℝ) (V : Field) (l : ℝ) :
    pcost h V l f x = 0 := by
  obtain ⟨ha,hb,hc⟩ := zero_jet hz
  simp [pcost,ha,hb,hc]

lemma pcost_nonneg (hv : l ≤ V x) (h : ℝ) (u : Field) : 0 ≤ pcost h V l u x :=
  add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg _))

lemma cost_congr (hm : M x = F x) (hv : V x = G x) (hf : f =ᶠ[𝓝 x] u) (l : ℝ) :
    cost M V l f x = cost F G l u x := by
  rw [cost,cost,hm,hv,hf.eq_of_nhds,(TubeLap.dx_congr hf).eq_of_nhds,
    (TubeLap.dy_congr hf).eq_of_nhds]

variable (z : Circuit d h 1 I n) (hv : Guard d h I δ C)
include z hv

lemma down_local (hm : Budget k h l m) (hf : Smooth (g.ell/h) f)
    (hp : 0 < met d h 1 x) (hx : x ∈ WaveTube.strip g h) :
    jac g h x * pcost h (potential d h I δ) m (down g k h f) (place g h x) ≤
      ccost (met d h 1) (pot d h 1 I δ) l f x := by
  have he : read g h (down g k h f) =ᶠ[𝓝 x] window k h * f :=
    (support k hf).nearby ⟨d.geo,z.pos⟩ hx
  rw [read_cost d.geo hx (down_test z k hf).1.contDiffOn,ccost]
  rcases le_total |√h*x.1| (1/3) with hn|hn
  · have ht := exact_metric d (hn.trans (by norm_num))
    have hq : read g h (potential d h I δ) x = pot d h 1 I δ x := exact_potential z δ hn
    rw [cost_congr ht.symm hq he,← ht]
    exact mul_le_mul_of_nonneg_left (compare hm (hf.diff _) (hv.cylinder _) _) hp.le
  rw [zero_cost (he.trans (near_zero k hn f)),mul_zero]
  exact mul_nonneg hp.le (nonneg_cost (hm.inc.trans (hm.cap.trans
    ((by norm_num : (1:ℝ) ≤ 2).trans (hv.cylinder x (by linarith))))) _ _)

lemma up_local (hm : Budget k h l m) (hf : ContDiffOn ℝ ∞ f g.Ω) (hx : x ∈ WaveTube.strip g h) :
    ccost (met d h 1) (pot d h 1 I δ) m (up g k h f) x ≤
    jac g h x * pcost h (potential d h I δ) l f (place g h x) := by
  have he : 1/8 ≤ |√h*x.1| → 2 ≤ read g h (potential d h I δ) x :=
    fun hu => hv.domain _ (subset_closure (inside d.geo hx)) (outer_strip d.geo z.pos hx hu)
  rw [read_cost d.geo hx hf,ccost]
  have hp := jac_pos d.geo hx
  rcases le_total |√h*x.1| (1/3) with hn|hn
  · have ht := exact_metric d (hn.trans (by norm_num))
    have hq : read g h (potential d h I δ) x = pot d h 1 I δ x := exact_potential z δ hn
    rw [cost_congr ht hq.symm (EventuallyEq.rfl (f:=up g k h f)),ht]
    exact mul_le_mul_of_nonneg_left (compare hm ((read_reg d.geo hx hf).differentiableAt
      (by simp)) he _) hp.le
  have hz : up g k h f =ᶠ[𝓝 x] fun _ => 0 := near_zero k hn _
  rw [zero_cost hz,mul_zero]
  exact mul_nonneg hp.le (nonneg_cost (hm.inc.trans (hm.cap.trans
    ((by norm_num : (1:ℝ) ≤ 2).trans (he (by linarith))))) _ _)

end Tangential.WaveCut
