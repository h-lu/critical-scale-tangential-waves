module
public import Proofs.DeformMove.Period

/-! The uniform bound on the dimensions below a positive threshold, with all periods and twists as stated in Gap. -/
@[expose] public noncomputable section
namespace Tangential.DeformMove
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open WholeGap DeformGap Deformation

variable {c : Cells} {Z W F : Field} {a b η T : ℝ}

lemma weaker {K E : Type} [NontriviallyNormedField K] [AddCommGroup E] [Module K E]
    {D : E → Prop} {m q : E → ℝ} {n : ℕ} (h : ¬ Directions K (Below D m q b) n)
    (ha : a ≤ b) : ¬ Directions K (Below D m q a) n := by
  rintro ⟨v,hv⟩
  apply h
  refine ⟨v,fun z hz => ?_⟩
  have ht := hv z hz
  exact ⟨ht.1,ht.2.1,ht.2.2.trans_le (mul_le_mul_of_nonneg_right ha ht.2.1.le)⟩

lemma zero_bound (hc : c.Lines) {v : Jet} (hv : CellForm none v) :
    sqMass univ v.1 ≤ frozenQ c 0 v := by
  have hr := hc.unitScale_pos
  have hh := scaled_gap hc (upper hc _ (zoom_plane (inv_pos.mpr hr) hv))
  rwa [zoom_back hr,hc.unitScale_sq,mul_inv_cancel₀ hc.v₀_pos.ne',one_mul] at hh

lemma zero (hc : c.Lines) (Z : Field) (hη : η ∈ Icc (0:ℝ) 1) :
    ¬ Directions ℝ (Below (planeD Z) planeMass (planeQ c 0 η) (1/2)) 1 := by
  intro h
  obtain ⟨v,hv,_⟩ := basis_test h
  obtain ⟨hv,hm,hq⟩ := hv 0
  have h1 : (1:ℝ)/2 * planeMass (v 0) ≤ (1+η)/2 * frozenQ c 0 (v 0).1 :=
    mul_le_mul (by linarith [hη.1]) (zero_bound hc hv.1) hm.le (by linarith [hη.1])
  have h2 := mul_nonneg (show 0 ≤ (1-η)/2 by linarith [hη.2])
    ((show 0 ≤ sqMass univ (v 0).2.1 from integral_nonneg fun _ => sq_nonneg _).trans
      (zero_bound hc hv.2.1))
  exact hq.not_ge (h1.trans (le_add_of_nonneg_right h2))

lemma centered_wave (hc : c.Planar) (hu : Matched (c.U W)) (hl : Least W T) :
    ∃ F : Field, Wave c.upper F T ∧ Translate W F := by
  have hp := (hc.1.matched_iff _).mp hu
  rcases hp with he|hp
  · subst W
    obtain ⟨s,z,t,h⟩ := hl.varies
    exact (h rfl).elim
  obtain ⟨ht,hf,_⟩ := hc.2.2.2.2.1.2.2 _ _ hp hl
  exact ⟨_,(hc.2.2.2.2.1.1 T ht).1,hf⟩

lemma shifted (hc : c.Planar) (hf : PositiveCell c.upper F) (hr : UnitFrame F Z) (a : ℝ)
    (hw : Direction c (shift F a) W) : W = rescaled c (shift Z a) := by
  have h := hf.smooth hc.1.isUpper
  exact hw.unique ((hr.shift h a).direction hc.1 (smooth_shift h a)) hc
    ((hc.1.matched_iff _).mpr (.inr (hf.shift a)))

theorem gap (hc : c.Planar) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ W Z, Matched (c.U W) → c.stress W 0 ≤ c.HStar-ε → Direction c W Z →
      ∀ η ∈ Icc (0:ℝ) 1, Gap c W Z η a := by
  have hr := hc.1.unitScale_pos
  obtain ⟨d,hd,hp,hw⟩ := pairs hc hε
  refine ⟨min (1/2) (d*c.unitScale^2),by positivity,fun W Z hu hs hz η hη =>
    ⟨fun he => ?_,fun h => ?_,fun L hl β => ?_⟩⟩
  · subst W
    exact weaker (zero hc.1 Z hη) (min_le_left ..)
  · have hq := hc.2.2.2.1
    obtain ⟨a,rfl⟩ := (hq.2.2.2.2.2 _ h).1
    obtain ⟨Y,hy⟩ := unit_pulse hc.1 hq
    rw [shifted hc ((hq.2.1 _).mpr rfl).1.1 hy a hz]
    apply weaker _ (min_le_right ..)
    apply (real_change hc.1 Y c.Q a η).gap
    rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),mul_one]
    exact real_gap (hp hy.toFrame hη)
  · obtain ⟨F,hF,a,rfl⟩ := centered_wave hc hu hl
    obtain ⟨Y,hy⟩ := unit_wave hc.1.isUpper hF
    rw [shifted hc hF.1 hy a hz]
    apply weaker _ (min_le_right ..)
    apply (complex_change hc.1 hF Y a η β).gap
    rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),mul_one]
    rw [hc.1.stress_shift hF.1] at hs
    exact complex_gap (hw hF hs hy.toFrame hη) β

end Tangential.DeformMove

