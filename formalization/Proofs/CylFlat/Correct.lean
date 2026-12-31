module
public import Proofs.CylFlat.Metric

/-! A small graph correction reducing the local PDE to the ordinary Laplacian. -/
@[expose] public noncomputable section
namespace Tangential.CylFlat
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylLow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e : ℝ} {S : System c T M V} {X Y : H T}


structure Correct (c : Cells) (M V f u w : Field) (R e : ℝ) : Prop where
  reg : ContDiff ℝ ∞ w
  sup : ∀ p, |w p| ≤ e
  eq : ∀ p : Pt, |p.1| ≤ R →
    lap (f-w) p = M p*V p*f p - u p - 2*c.upper p.1*w p

lemma correction (ctl : Control S a L C) (w : Candidate S D l f u)
    (hr : 0 ≤ r) (hm : Close M (R+2) r) :
    ∃ v, Correct c M V f u v R (3*(16*r*(D*√T))) := by
  obtain ⟨X,hx,hn⟩ := w.graph
  obtain ⟨Y,hy,hb,hq⟩ := clip_solution S X (hx.symm ▸ w.smooth) hr hm
  rw [hx] at hq
  refine ⟨_,hy.reg,fun p => (ctl.sup Y p).trans (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left hn (by positivity))) (by norm_num)),?_⟩
  intro p hp
  have h1 := congrFun w.source.eq p
  rw [← S.expression w.source.regular] at h1
  have h2 := hq p hp
  rw [lap_sub w.source.regular.contDiffAt (hy.reg.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffAt]
  simp only [CylBase.expression,perturb,Galerkin.A,liftLine,Pi.add_apply,Pi.sub_apply,
    Pi.neg_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul] at h1 h2
  linear_combination -h1 + h2 + f p * S.potential p

lemma reduce (d : Built g c A I₀) (hD : 0 < D) (R : ℝ) (he : 0 < e) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, CylPath.Path d h ρ I →
      ∀ δ (S : System c (g.ell/h) (met d h ρ) (pot d h ρ I δ)) a L C,
        Control S a L C → ∀ l f u, Candidate S D l f u →
        ∃ w, Correct c (met d h ρ) (pot d h ρ I δ) f u w R e := by
  have hg := d.geo.length
  let K := e/(3*16*D*√g.ell)
  have hK : 0 < K := by unfold K; positivity
  filter_upwards [close d (R+2) hK] with h hk ρ I z δ S a L C ctl l f u w
  have ht : 3*(16*(K*√h)*(D*√(g.ell/h))) = e := by
    rw [Real.sqrt_div hg.le]
    have hs := Real.sqrt_pos.mpr z.pos
    have hL := Real.sqrt_pos.mpr hg
    unfold K
    field_simp
  rw [← ht]
  exact correction ctl w (by positivity) (hk ρ z.slope)

end Tangential.CylFlat
