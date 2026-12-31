module
public import Proofs.WaveQuasi.Test

/-! The small source relative to phase mass is flat, uniformly over the positive-action roots. -/
@[expose] public noncomputable section
namespace Tangential.WaveQuasi
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial CylColumns CylSize WaveResidual

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

open scoped RealInnerProductSpace

open Wall LevelInverse

variable {U : Wall.System g h u} {X Y : graph g.Ω} {R₁ R₂ : H g.Ω} {J₁ J₂ : Jet}


lemma mass_bound (hg : g.Admissible) (hf : Wall.L g.Ω f) (hb : ∀ x ∈ g.Ω, |f x| ≤ C) :
    sqMass g.Ω f ≤ volume.real g.Ω * C^2 := by
  have hd := Wall.domain hg
  let := hd.finite
  have hc : Integrable (fun _ : Pt => C^2) (Wall.μ g.Ω) := integrable_const _
  have hi := integral_mono_ae hf.integrable_sq hc (by
    filter_upwards [ae_restrict_mem hg.isOpen.measurableSet] with x hx
    exact sq_le_sq.mpr ((hb x hx).trans (le_abs_self _)))
  rwa [setIntegral_const,smul_eq_mul] at hi

lemma relative (d : Built g c A I₀) (hP : 0 < P) (hm : 0 < t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ δ,
      0 < sqMass g.Ω (psi d h I δ) ∧
      sqMass g.Ω (load d h I δ) ≤ (h^t)^2 * sqMass g.Ω (psi d h I δ) := by
  obtain ⟨a,ha,hb⟩ := mass d
  obtain ⟨C,hC,hc⟩ := source d hP (t+1) (by positivity)
  obtain ⟨K,_,hg⟩ := guards d
  have ht : Tendsto (fun h : ℝ => volume.real g.Ω*C^2*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
      (volume.real g.Ω*C^2)
  filter_upwards [hb,Wall.small_iff.mp hc,hg,ht.eventually (gt_mem_nhds ha)]
    with h hv hu hguard hs I n z hi δ
  have hj := hv I n z δ
  have hh := z.pos
  have hf := (Wall.domain d.geo).mass (load_reg z (hguard I n z δ)).continuousOn
  refine ⟨(mul_pos ha hh).trans_le hj,?_⟩
  apply le_trans (mass_bound d.geo hf (fun x _ => hu I n z hi δ x))
  rw [Real.rpow_add hh,Real.rpow_one]
  have he := mul_le_mul_of_nonneg_right (show volume.real g.Ω*C^2*h ≤ a from le_of_lt hs) hh.le
  exact (show volume.real g.Ω * (C*(h^t*h))^2 =
    (h^t)^2 * (volume.real g.Ω*C^2*h*h) by ring).trans_le
    (mul_le_mul_of_nonneg_left (he.trans hj) (sq_nonneg _))

lemma phase_test_of_relative (z : Circuit d h 1 I n) (hv : Guard d h I δ C)
    (he : 0 ≤ e) (hp : 0 < sqMass g.Ω (psi d h I δ))
    (hs : sqMass g.Ω (load d h I δ) ≤ e^2 * sqMass g.Ω (psi d h I δ)) :
    GapForm.Test (HOne g.Ω) g.mass (g.Q h (state d h I δ))
      (pairing g (psi d h I δ)) (jet (psi d h I δ)) e := by
  obtain ⟨U⟩ := WaveCut.system z hv
  have hc := (load_reg z hv).continuousOn
  have hf := U.dom.mass hc
  obtain ⟨X,hx,hr⟩ := compact_law U (phase_test z δ) d.geo hf.coeFn_toLp hc
  exact test hx hr he hp ((Wall.sq_eq hf.coeFn_toLp).trans_le hs)

lemma compression (z : Circuit d h 1 I n) (hv : Guard d h I δ C)
    (hw : WaveCut.Window d h I δ n γ e) (he : 0 ≤ ε) (hs : 4*ε < γ)
    (hp : 0 < sqMass g.Ω (psi d h I δ))
    (hr : sqMass g.Ω (load d h I δ) ≤ ε^2 * sqMass g.Ω (psi d h I δ)) :
    CompressionGap (HOne g.Ω) g.mass (g.Q h (state d h I δ))
      (fun v => pairing g (psi d h I δ) v = 0) n γ := by
  obtain ⟨ε',_,hb⟩ := hw
  have hb' : GapForm.Band (g.eigenvalue h (state d h I δ)) n γ (max ε ε') :=
    ⟨hb.index,by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
                 exact max_lt hs hb.small,
      hb.left,hb.center.trans (le_max_right ..),hb.right⟩
  have ht := phase_test_of_relative z hv (he.trans (le_max_left ε ε')) hp
    (hr.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ he (le_max_left ε ε') 2) hp.le))
  exact hb'.compression (WaveCut.spectrum z hv) ht

end Tangential.WaveQuasi
