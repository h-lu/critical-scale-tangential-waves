module
public import Proofs.IndexTube.Data

/-! Uniform lower growth of the shifted physical potential, including the exterior of the tubular chart. -/
@[expose] public noncomputable section
namespace Tangential.IndexTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube Tangential.Geometry SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {i j m : ℕ} {C B T M R l ε e z D α β k w v : ℝ}
    {u f W : Field} {L Y Z₁ : Steps} {U : Solutions} {φ ψ : ℕ → ℕ} {X : ℕ → Pt} {H : Line}

def Floor (g : Geometry) (h : ℝ) (u : Field) (a D : ℝ) :=
  ∀ x ∈ g.Ω, a*(g.distCurve x/h)-D ≤ g.potential h u x - h

lemma floor_seq (hg : g.Admissible) (hu : g.Upper c A) (hb : 0 < B)
    (hs : g.SequenceBound A B L U) :
    ∃ a D, 0 < a ∧ 0 < D ∧ ∀ᶠ k in atTop, Floor g (L k) (U k) a D := by
  obtain ⟨a,C,ha,_,ht⟩ := WindowTest.selected hg hu
  obtain ⟨b,hb',hq⟩ := Wall.Decay.distance_lower hg
  refine ⟨2*a*b,2*B+1,by positivity,by positivity,?_⟩
  filter_upwards [hs.1.eventually (Wall.small_iff.mp ht),hs.2,
    (hs.1.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)]
    with n hn hl hh x hx
  have h₁ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hq x (subset_closure hx)) hl.1.1.le) ha.le
  have h₂ := (hn.growth x (subset_closure hx)).1
  have h₃ := (abs_le.mp (hl.2 x (subset_closure hx))).2
  have he : g.potential (L n) (U n) x =
      2*(g.Bh A (L n) x - Geometry.deficit A (L n) (U n) x) := by
    rw [potential,Bh,Geometry.deficit,← sub_div,sub_sub_sub_cancel_left,mul_div_assoc]
  rw [he]
  rw [mul_div_assoc] at h₁
  linarith only [ha,h₁,h₂,h₃,hh]

lemma Floor.tube (h₁ : Floor g h u a D) (hg : g.Admissible) (hh : 0 < h)
    (hx : x ∈ WaveTube.strip g h) :
    a*|x.1|-D ≤ read g h (g.potential h u) x - h := by
  specialize h₁ _ (inside hg hx)
  rw [distance_eq hg hx,abs_mul,abs_of_pos hh,mul_div_cancel_left₀ _ hh.ne'] at h₁
  exact h₁

lemma exterior (hg : g.Admissible) (hu : g.Upper c A) (hb : 0 < B)
    (hs : g.SequenceBound A B L U) :
    ∀ᶠ k in atTop, ∀ x ∈ g.Ω \ TubeMeasure.zone g, L k ≤ g.potential (L k) (U k) x := by
  obtain ⟨a,D,ha,hD,h⟩ := floor_seq hg hu hb hs
  filter_upwards [h,hs.2, (outer_limit (U:=U) hg hs.1).eventually (eventually_ge_atTop (D/a))]
    with n hn hl hm x hx
  have ht := hl.1.1
  have h₀ : g.r₀ ≤ g.distCurve x := le_of_not_gt hx.2
  have hh := hm.trans (show g.r₀/L n ≤ g.distCurve x/L n from
    div_le_div_of_nonneg_right h₀ ht.le)
  exact sub_nonneg.mp ((sub_nonneg.mpr ((div_le_iff₀' ha).mp hh)).trans (hn _ hx.1))

lemma small (hg : g.Admissible) (hl : Tendsto L atTop (𝓝[>] 0)) :
    ∀ᶠ k in atTop, 2*√(L k) < g.r₀ := by
  have h₀ : Tendsto (fun k => 2*√(L k)) atTop (𝓝 0) := by
    simpa using (hl.mono_right nhdsWithin_le_nhds).sqrt.const_mul 2
  exact h₀.eventually (gt_mem_nhds hg.tubular.1)

lemma bounds (hg : g.Admissible) (hu : g.Upper c A) (hb : 0 < B)
    (hs : g.SequenceBound A B L U) :
    ∃ e D, 0 < e ∧ 0 < D ∧ ∀ᶠ k in atTop, Bound (seq g L U k) e D := by
  obtain ⟨a,D,ha,hD,h⟩ := floor_seq hg hu hb hs
  obtain ⟨b,hb',hJ⟩ := TubeMeasure.factor_lower hg
  let e := min b (min (1/2) (b*a))
  have he : 0 < e := lt_min hb' (lt_min (by norm_num) (mul_pos hb' ha))
  have hD' : 0 < 2*D := by positivity
  refine ⟨e,2*D,he,hD',?_⟩
  filter_upwards [h,hs.2,small hg hs.1] with k hk hs' hl
  have hh := hs'.1.1
  refine ⟨he,hD',smaller hh hl,continuous hg hs'.1 hl,?_⟩
  intro x hx
  have hx' : x ∈ WaveTube.strip g (L k) := by rwa [← outer (u:=U k) hh]
  have h₁ : b ≤ jac g (L k) x := hJ _ (slow (L k) x) hx'
  have h₂ : jac g (L k) x < 2 := TubeMeasure.factor_upper hg (p:=slow (L k) x) hx'
  have hj := jac_pos hg hx'
  refine ⟨(min_le_left ..).trans h₁,?_,?_⟩
  · have hem : e ≤ 1/2 := (min_le_right ..).trans (min_le_left ..)
    exact hem.trans (by exact (one_div_le_one_div_of_le hj h₂.le).trans_eq (one_div _))
  have hem : e ≤ b*a := (min_le_right ..).trans (min_le_right ..)
  have h₃ := mul_le_mul_of_nonneg_left (hk.tube hg hh hx') hj.le
  change e*|x.1|-2*D ≤ jac g (L k) x * (read g (L k) (g.potential (L k) (U k)) x - L k)
  linarith only [h₃,mul_le_mul_of_nonneg_right (hem.trans
    (mul_le_mul_of_nonneg_right h₁ ha.le)) (abs_nonneg x.1),mul_le_mul_of_nonneg_right h₂.le hD.le]

end Tangential.IndexTube
