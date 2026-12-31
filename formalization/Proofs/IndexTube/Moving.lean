module
public import Proofs.IndexTube.Confine

/-! Potential and Jacobian limits in a chart with moving fast-coordinate base and moving evaluation point. -/
@[expose] public noncomputable section
namespace Tangential.IndexTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube Tangential.Geometry SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {i j m : ℕ} {C B T M R l ε e z D α β k w v : ℝ}
    {u f W : Field} {L Y Z₁ : Steps} {U : Solutions} {φ ψ : ℕ → ℕ} {X : ℕ → Pt} {H : Line}

def centers (L Y : Steps) : Steps := fun n => L n * Y n

def points (r : ℝ) (Y : Steps) (X : ℕ → Pt) (n : ℕ) := coords r (Y n) (X n)

lemma slow_limit (hl : Tendsto L atTop (𝓝[>] 0)) (hy : Tendsto (centers L Y) atTop (𝓝 y))
    (hx : Tendsto X atTop (𝓝 x)) (r : ℝ) :
    Tendsto (fun n => slow (L n) (points r Y X n)) atTop (𝓝 (y,r*x.1)) := by
  have h₀ := hl.mono_right nhdsWithin_le_nhds
  have hs := ((continuous_fst.tendsto x).comp hx).const_mul r
  have ht := ((continuous_snd.tendsto x).comp hx).const_mul r
  have he := (h₀.mul ht).add hy
  rw [zero_mul,zero_add] at he
  simpa only [slow,points,coords,centers,mul_add,Function.comp_apply] using he.prodMk_nhds hs

lemma metric (hg : g.Admissible) (hl : Tendsto L atTop (𝓝[>] 0))
    (hy : Tendsto (centers L Y) atTop (𝓝 y)) (hx : Tendsto X atTop (𝓝 x)) (r : ℝ) :
    Tendsto (fun n => jac g (L n) (points r Y X n)) atTop (𝓝 1) := by
  have hm := slow_limit hl hy hx r
  have h₁ := (hg.frame.curvature_cont.tendsto y).comp
    ((continuous_fst.tendsto _).comp hm)
  have h₂ := (continuous_snd.tendsto _).comp hm
  have ht := (((h₁.mul (hl.mono_right nhdsWithin_le_nhds)).mul h₂).const_add 1)
  simpa only [mul_zero,zero_mul,add_zero] using! ht

lemma upper (d : Built g c A I₀) (hl : Tendsto L atTop (𝓝[>] 0))
    (hy : Tendsto (centers L Y) atTop (𝓝 y)) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => read g (L n) (g.Bh A (L n)) (points (scale g y)⁻¹ Y X n)) atTop
      (𝓝 (scale g y^2 * c.upper x.1)) := by
  let r := (scale g y)⁻¹
  have h := d.coeff.trace
  have hf : Wall.Expansion.First d.coeff.T (SelectCell.lead g c) := by
    have h₁ : Wall.Expansion.First d.coeff.T (Wall.Expansion.term d.coeff.T 0) :=
      h.series.first h.radius
    rw [h.start] at h₁
    exact h₁
  have hm := slow_limit hl hy hx r
  have ht := SelectCell.along h.series h.radius hf hl hm
  rw [SelectCell.lead_eq d.geo,show scale g y*(r*x.1) = x.1 by
    rw [← mul_assoc,show scale g y*r = 1 from mul_inv_cancel₀ (scale_pos d.geo y).ne',one_mul]] at ht
  have he := (hl.mono_right nhdsWithin_le_nhds).mul ((continuous_snd.tendsto _).comp hm).abs
  rw [zero_mul] at he
  refine ht.congr' ?_
  filter_upwards [hl.eventually h.near,he.eventually (gt_mem_nhds h.radius)] with n hn hh
  exact hn _ hh

lemma height (hg : g.Admissible) (hl : Tendsto L atTop (𝓝[>] 0))
    (hy : Tendsto (centers L Y) atTop (𝓝 y)) (hx : Tendsto X atTop (𝓝 x))
    (hw : LocalSmooth (TubeLimit.seen g A L (centers L Y) U) W) :
    Tendsto (fun n => read g (L n) (Geometry.deficit A (L n) (U n))
      (points (scale g y)⁻¹ Y X n)) atTop (𝓝 (scale g y^2 * W x)) := by
  let r := (scale g y)⁻¹
  have ht : Tendsto (fun n => scale g (centers L Y n)) atTop (𝓝 (scale g y)) :=
    (hg.third_cont.tendsto _).comp hy
  let P (n : ℕ) := SelectCell.cellPoint g (centers L Y n) (r*(X n).2) (r*(X n).1)
  have hP : Tendsto P atTop (𝓝 x) := by
    have h₁ := ht.mul (((continuous_fst.tendsto x).comp hx).const_mul r)
    have h₂ := ht.mul (((continuous_snd.tendsto x).comp hx).const_mul r)
    simpa only [r,mul_inv_cancel_left₀ (scale_pos hg y).ne',Prod.mk.eta] using! h₁.prodMk_nhds h₂
  refine ((ht.pow 2).mul (SmoothLimit.follows hw _ _ hP)).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hl).2] with n hn
  change 0 < L n at hn
  have he := SelectCell.spot_eq hg hn A (U n) (centers L Y n) (r*(X n).2) (r*(X n).1)
  rw [SelectCell.spot,centers,mul_div_cancel_left₀ _ hn.ne',add_comm] at he
  exact he.symm

end Tangential.IndexTube
