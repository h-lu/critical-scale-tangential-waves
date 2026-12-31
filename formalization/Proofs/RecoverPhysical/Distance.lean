module
public import Proofs.RecoverPhysical.Lift

/-! The reference distance is controlled by the initial Cartesian radius plus a flat tail. -/
@[expose] public noncomputable section
namespace Tangential.RecoverPhysical
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam RecoverOrbit CapField WaveTrial TubeMeasure 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

lemma sup_le (hg : g.Admissible) (hh : g.Size f K) : g.supNorm f ≤ K := by
  have hn : g.closed.Nonempty := hg.2.1.nonempty.mono subset_closure
  refine csSup_le (hn.image (fun x => |f x|)) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact hh x hx

lemma compare_zero (u : Path d h 1 I) (hk : ProfileBound d h K)
    (hK : 0 < K) (δ : ℝ) (x : Pt) :
    |free d h I δ x - free d h 0 0 x| ≤ K * bound I := by
  have he : zed d h 0 0 x.1 = 0 := by simp [zed,polar]
  rw [free_eq,free_eq,he]
  apply (hk _ _ _ _ ((zed_act u.act.1 _ _ _ _).trans_le u.act.2)
    (act_zero.trans_le d.range.1.le)).trans
  rw [sub_zero]
  refine mul_le_mul_of_nonneg_left ((norm_le_mag _).trans ?_) hK.le
  rw [mag_eq,zed_act u.act.1]

theorem reference (w : Selection d I₁ I₂ B) (hl : g.Localization c A) :
    ∃ C > 0, AllOrders fun e h => ∀ u, near w h u →
      d.approx.DistanceToRef g A h u ≤ e + C * bound (initial w h u) := by
  obtain ⟨K,hK,hk⟩ := cut_bound d.inner
  obtain ⟨L,hL,hl'⟩ := profile_bound d
  refine ⟨K*L,by positivity,fun m hm => ?_⟩
  filter_upwards [follows w (m+1) (by positivity),tail d hl w.bound (m+1) (by positivity),
    w.uniform,disk_path w,hl',RecoverOrbit.reduce (1+K^2+K) (lt_add_one m)]
      with h ht he hw hd hl hs u hu
  have hz := (hd u hu).1
  have ha := (Real.rpow_pos_of_pos hz.pos (m+1)).le
  have hb : 0 ≤ bound (initial w h u) := sqrt_nonneg _
  have hg (x : Pt) (hx : |x.1| ≤ g.ell/h) :
      |CapField.value d h (deficit A h u) x - free d h 0 0 x| ≤
        h^(m+1) + L * bound (initial w h u) :=
    (abs_sub_le ..).trans (add_le_add (ht u hu x hx) (compare_zero hz hl hL _ x))
  have hc := physical hz.valid (he _ (hw u hu).1) ha (ref_lift hz.valid)
    hk hK (add_nonneg ha (mul_nonneg hL.le hb)) hg
  apply (sup_le d.geo hc).trans
  linarith only [hs]

lemma trigger (he : e ≤ r/2) (hr : 0 < r) (hr' : r ≤ η)
    (hd : η ≤ e + C*bound I) (hi : 0 ≤ I) :
    η^2 ≤ 8*C^2*I := by
  have ht : η ≤ 2*C*bound I := by linarith
  have hh := pow_le_pow_left₀ (hr.le.trans hr') ht 2
  rw [mul_pow,show bound I ^ 2 = 2*I from Real.sq_sqrt (by positivity)] at hh
  linarith only [hh]

theorem gate (w : Selection d I₁ I₂ B) (hl : g.Localization c A) :
    ∃ K > 0, ∀ μ : ℝ, 0 < μ → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, near w h u →
      h^μ ≤ d.approx.DistanceToRef g A h u →
      h^(2*μ+1) ≤ initial w h u ∧ (d.approx.DistanceToRef g A h u)^2 ≤ K*initial w h u := by
  obtain ⟨C,hC,hb⟩ := reference w hl
  let K := 8*C^2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,fun μ hμ => ?_⟩
  filter_upwards [hb (μ+1) (by positivity),RecoverOrbit.scale 1 (half_pos one_pos) (lt_add_one μ),
    RecoverOrbit.reduce K (lt_add_one (2*μ)),self_mem_nhdsWithin] with h he ht hk hh u hu hi
  have hp := mem_Ioi.mp hh
  have ha := trigger (r:=h^μ) (e:=h^(μ+1)) (by linarith only [ht])
    (Real.rpow_pos_of_pos hp μ) hi (he u hu) (act _)
  refine ⟨le_of_mul_le_mul_left (hk.trans ?_) hK,ha⟩
  rw [mul_comm (2:ℝ) μ,Real.rpow_mul hp.le,Real.rpow_two]
  exact (pow_le_pow_left₀ (Real.rpow_pos_of_pos hp μ).le hi 2).trans ha

end Tangential.RecoverPhysical
