module
public import Proofs.IndexTube.Moving

/-! The actual shifted and unshifted coefficients converge to the same normalized cell potential. -/
@[expose] public noncomputable section
namespace Tangential.IndexTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube Tangential.Geometry SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {i j m : ℕ} {C B T M R l ε e z D α β k w v : ℝ}
    {u f W : Field} {L Y Z₁ : Steps} {U : Solutions} {φ ψ : ℕ → ℕ} {X : ℕ → Pt} {H : Line}

def scaled (g : Geometry) (L Y : Steps) (U : Solutions) (y : ℝ) :=
  fun n => (seq g L U n).zoom (scale g y)⁻¹ (Y n)

lemma potential_limit (d : Built g c A I₀) (hl : Tendsto L atTop (𝓝[>] 0))
    (hy : Tendsto (centers L Y) atTop (𝓝 y)) (hx : Tendsto X atTop (𝓝 x))
    (hw : LocalSmooth (TubeLimit.seen g A L (centers L Y) U) W) :
    Tendsto (fun n => read g (L n) (g.potential (L n) (U n)) (points (scale g y)⁻¹ Y X n))
      atTop (𝓝 (scale g y^2 * (2*c.U W x))) := by
  have hm := ((upper d hl hy hx).sub (height d.geo hl hy hx hw)).const_mul 2
  rw [show 2 * (scale g y^2 * c.upper x.1 - scale g y^2 * W x) =
    scale g y^2*(2*c.U W x) by simp only [Cells.U,Pi.sub_apply,liftLine]; ring] at hm
  refine hm.congr fun n => ?_
  change 2*(g.Bh A (L n) _ - Geometry.deficit A (L n) (U n) _) = g.potential (L n) (U n) _
  rw [potential,Bh,Geometry.deficit,← sub_div,sub_sub_sub_cancel_left,mul_div_assoc]

lemma three (d : Built g c A I₀) (hl : Tendsto L atTop (𝓝[>] 0))
    (hy : Tendsto (centers L Y) atTop (𝓝 y)) (hx : Tendsto X atTop (𝓝 x))
    (hw : LocalSmooth (TubeLimit.seen g A L (centers L Y) U) W) :
    Tendsto (fun n => (scaled g L Y U y n).mx (X n)) atTop (𝓝 1) ∧
    Tendsto (fun n => (scaled g L Y U y n).my (X n)) atTop (𝓝 1) ∧
    Tendsto (fun n => (scaled g L Y U y n).lo (X n)) atTop (𝓝 (2*c.U W x)) ∧
    Tendsto (fun n => (scaled g L Y U y n).hi (X n)) atTop (𝓝 (2*c.U W x)) := by
  have hJ := metric d.geo hl hy hx (scale g y)⁻¹
  have hV := potential_limit d hl hy hx hw
  have hh := hl.mono_right nhdsWithin_le_nhds
  have he : ((scale g y)⁻¹)^2 * (scale g y^2*(2*c.U W x)) = 2*c.U W x := by
    rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (scale_pos d.geo y).ne')]
  refine ⟨hJ,?_,?_,?_⟩
  · simpa only [inv_one] using! hJ.inv₀ one_ne_zero
  · have hq := (hJ.mul (hV.sub hh)).const_mul (((scale g y)⁻¹)^2)
    rw [sub_zero,one_mul,he] at hq
    exact hq
  have hq := (hJ.mul hV).const_mul (((scale g y)⁻¹)^2)
  rw [one_mul,he] at hq
  exact hq

lemma near_data (d : Built g c A I₀) (hb : 0 < B) (hs : g.SequenceBound A B L U)
    (hy : Tendsto (centers L Y) atTop (𝓝 y))
    (hw : LocalSmooth (TubeLimit.seen g A L (centers L Y) U) W) :
    Near (scaled g L Y U y) (c.U W) := by
  have hr := inv_pos.mpr (scale_pos d.geo y)
  refine ⟨TubeLimit.matched d.geo d.upper hb hs hy hw,
    (inner_limit (g:=g) (U:=U) hs.1).atTop_div_const hr,?_,?_⟩
  · obtain ⟨e,D,he,hD,h⟩ := bounds d.geo d.upper hb hs
    exact ⟨_,_,lt_min he (mul_pos (mul_pos (sq_pos_of_pos hr) he) hr),
      mul_pos (sq_pos_of_pos hr) hD,h.mono fun n hn => hn.zoom hr (Y n)⟩
  intro φ hφ X x hx
  exact three (Y:=Y ∘ φ) (U:=U ∘ φ) d (hs.1.comp hφ.tendsto_atTop)
    (hy.comp hφ.tendsto_atTop) hx (SmoothLimit.subseq hw hφ.tendsto_atTop)

end Tangential.IndexTube
