module
public import Proofs.CapEmbed.Injective

/-! Uniform separation for distant phase parameters, over the entire arclength cover. -/
@[expose] public noncomputable section
namespace Tangential.CapEmbed
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ}  {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e : ℝ} {u v : Field} {F : ℝ → Field} {P₀ : Line}
    {X Y : Pt}

lemma in_zone (y : ℝ) (hz : action Z ≤ I₀) : ((1,y,Z) : Point) ∈ zone I₀ :=
  ⟨⟨zero_le_one,le_rfl⟩,hz⟩

variable (d : Built g c A I₀)

lemma periodic (Z : Pt) : Function.Periodic (fun y => frozen d (1,y,Z)) g.ell := by
  intro y
  exact Prod.ext (congrArg pack ((d.coeff.regular d.act d.geo 0).periodic (1,y,Z)))
    (congrArg pack ((d.coeff.momentum d.act d.geo 0).periodic (1,y,Z)))

lemma compact_bound (hr : 0 < r) :
    ∃ b > 0, ∀ y X Y, action X ≤ I₀ → action Y ≤ I₀ → r ≤ ‖X-Y‖ →
      b ≤ ‖frozen d (1,y,X) - frozen d (1,y,Y)‖ := by
  let S := Icc 0 g.ell ×ˢ {Z : Pt | action Z ≤ I₀} ×ˢ {Z : Pt | action Z ≤ I₀}
  let D := S ∩ {p : ℝ × Pt × Pt | r ≤ ‖p.2.1-p.2.2‖}
  let f := fun p : ℝ × Pt × Pt => ‖frozen d (1,p.1,p.2.1) - frozen d (1,p.1,p.2.2)‖
  have hs : IsCompact S := isCompact_Icc.prod ((compact_disk _).prod (compact_disk _))
  have hd : IsCompact D := hs.inter_right (isClosed_le continuous_const (by fun_prop))
  have hf : ContinuousOn f D := by
    intro z hz
    exact (((frozen_reg d (in_zone z.1 hz.1.2.1)).continuousAt.comp (f:=(fun p : ℝ × Pt × Pt => (1,p.1,p.2.1))) (by fun_prop)).sub
      ((frozen_reg d (in_zone z.1 hz.1.2.2)).continuousAt.comp (f:=(fun p : ℝ × Pt × Pt => (1,p.1,p.2.2))) (by fun_prop))).norm.continuousWithinAt
  have hp : ∀ z ∈ D, 0 < f z := by
    rintro ⟨y,X,Y⟩ ⟨⟨_,hx,hy⟩,he⟩
    apply norm_pos_iff.mpr
    intro h
    have hh : X = Y := injective d hx hy (y:=y) (sub_eq_zero.mp h)
    exact hr.not_ge (by simpa only [hh,sub_self,norm_zero] using (show r ≤ ‖X-Y‖ from he))
  obtain ⟨b,hb,hm⟩ := hd.exists_forall_le' hf hp
  refine ⟨b,hb,fun y X Y hx hy he => ?_⟩
  have hper : Function.Periodic (fun t => f (t,X,Y)) g.ell :=
    fun t => congrArg norm (congrArg₂ (· - ·) (periodic d X t) (periodic d Y t))
  obtain ⟨t,ht,hq⟩ := PhasePath.reduce hper d.geo y
  exact (hm (t,X,Y) ⟨⟨ht,hx,hy⟩,he⟩).trans_eq hq

theorem separate (hr : 0 < r) :
    ∃ b > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y X Y, action X ≤ I₀ → action Y ≤ I₀ →
      ‖sheet d h (1,y,X) - sheet d h (1,y,Y)‖ < b → ‖X-Y‖ < r := by
  obtain ⟨b,hb,hm⟩ := compact_bound d hr
  obtain ⟨C,_,hc⟩ := CapSpace.estimate d
  refine ⟨b/2,half_pos hb,?_⟩
  have hl : ∀ᶠ h in 𝓝[>] (0:ℝ), C*h ≤ b/4 :=
    (continuousAt_id.const_mul C).continuousWithinAt.eventually (ge_mem_nhds (by simp [hb]))
  filter_upwards [hc,hl] with h hh hv y X Y hx hy he
  by_contra! hn
  have ht := hm y X Y hx hy hn
  have h₁ := hh _ (in_zone y hx)
  have h₂ := hh _ (in_zone y hy)
  rw [norm_sub_rev] at h₁
  linarith only [he,hv,h₁,h₂,ht,norm_sub_le_norm_sub_add_norm_sub
    (frozen d (1,y,X)) (sheet d h (1,y,X)) (frozen d (1,y,Y)),
    norm_sub_le_norm_sub_add_norm_sub (sheet d h (1,y,X)) (sheet d h (1,y,Y)) (frozen d (1,y,Y))]

end Tangential.CapEmbed
