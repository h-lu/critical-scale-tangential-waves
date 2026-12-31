module
public import Proofs.CapSample.View

/-! Ordering the power threshold and the small-parameter choices in the compactness argument. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift CapField CapTrack

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ}

lemma not_absorbed (hf : ¬ Absorbed d B) (he : 0 < e) :
    ∃ n : ℕ, ∃ᶠ h in 𝓝[>] (0:ℝ), ∃ f z, Sample d B h f z ∧
      amplitude d h f z ≤ e ∧ h^n < amplitude d h f z := by
  by_contra! hn
  exact hf ⟨e,he,hn⟩

lemma relative (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (he : 0 < e) :
    ∃ r > 0, ∀ n : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f z, Sample d B h f z →
      amplitude d h f z ≤ r → h^n ≤ amplitude d h f z →
      ∀ t, mag (deviation d h z t) ≤ e*amplitude d h f z := by
  obtain ⟨D,hD,hd⟩ := quadratic d hl hb
  refine ⟨e/2/D,by positivity,fun n => ?_⟩
  obtain ⟨K,hK,hk⟩ := hd (n+1)
  filter_upwards [hk,CapInterp.power_small K (half_pos he) n] with h ht he' f z hw ha hp t
  obtain ⟨C,r,I,a,hc,hr,hz⟩ := hw.projected
  apply (ht C hc r hr f hw.bounded I a z hz t _ hw.upper (hw.le t)).trans
  have h₀ := (le_div_iff₀' hD).mp ha
  rw [sq,← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right h₀ hw.nonneg,he' _ hp]

lemma rotating (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (hr : 1 ≤ R) :
    ∃ r > 0, ∀ n : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f z, Sample d B h f z →
      amplitude d h f z ≤ r → h^n ≤ amplitude d h f z →
      ∀ t, ∀ x : Pt, |x.1-t| ≤ R+1 →
        |CapInterp.diff d h f (action (z t)) (offset d h (z t) t) x| ≤ 2*amplitude d h f z := by
  obtain ⟨K,hK,hk⟩ := profile_bound d
  obtain ⟨L,hL,hs⟩ := rate_bound d
  obtain ⟨e,he,ht⟩ := across d hK hL (show 0 ≤ R+1 by linarith)
  obtain ⟨r,hr,hy⟩ := relative d hl hb he
  refine ⟨r,hr,fun n => ?_⟩
  filter_upwards [hk,hs,hy n] with h hc hd hf f z hw ha hp
  exact ht h hw.valid hd hc z (hw.smooth.differentiable (by simp)) hw.disk _ hw.nonneg
    (hf f z hw ha hp) f hw.le

theorem windows (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B)
    (hf : ¬ Absorbed d B) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ R : ℝ, 1 ≤ R →
      ∃ w : View d a D, w.h ≤ e ∧ w.size = R ∧ w.tol = e := by
  obtain ⟨a,D,ha,hD,hg⟩ := CapInterp.potential_growth d hb
  refine ⟨a,D,ha,hD,fun e he R hr => ?_⟩
  obtain ⟨r,hr',hy⟩ := rotating d hl hb hr
  obtain ⟨n,hn⟩ := not_absorbed hf (lt_min hr' he.1)
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ e := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds he.1)
  obtain ⟨h,⟨f,z,hw,hs,hp⟩,ht,hg,hu,hc⟩ := (hn.and_eventually
    (hh.and (hg.and ((hy n).and (CapInterp.accuracy d hl hb n he.1))))).exists
  have hη := (pow_pos hw.valid.1 _).trans hp
  obtain ⟨t,s,h₁,h₂⟩ := hw.peak hη
  obtain ⟨hs',hs''⟩ := le_min_iff.mp hs
  have h₃ := hu f z hw hs' hp.le t
  have hv := path hw.valid (hw.disk t)
  have h₄ : CylPath.phase d h 1 (action (z t)) (offset d h (z t) t) t ∈ Icc (-π) π := by
    rw [CylPath.phase,offset,add_sub_cancel]
    exact abs_le.mp (Complex.abs_arg_le_pi _)
  obtain ⟨w,heq,hsize,htol⟩ := make hw hη hs'' he.2 hr h₁ h₂ _ _ hv h₄
    (start d h (z t) t) h₃ (hg _ hw.bounded _ hv _) (hc _ hw.bounded _ hv _ _ hp.le t R h₃)
  exact ⟨w,heq.trans_le ht,hsize,htol⟩

end Tangential.CapSample
