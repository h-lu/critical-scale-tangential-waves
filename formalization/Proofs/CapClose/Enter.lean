module
public import Proofs.CapClose.Central

/-! The physical sup alternative enters the very same L² section tube at zero action. -/
@[expose] public noncomputable section
namespace Tangential.CapClose
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall CapField CapOrbit CapDrift CapSpace WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

lemma majorant (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) :
    ∃ G : Line, Integrable G ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ t s, |(gap d h f t 0).1 s| ≤ G s ∧ |(gap d h f t 0).2 s| ≤ G s := by
  obtain ⟨a,C,ha,hC,hc⟩ := value_decay d hl hb
  obtain ⟨b,D,hb',hD,hd⟩ := speed_decay d hl hb
  obtain ⟨K,hK,hk⟩ := CapOrbit.decay d
  obtain ⟨L,hL,hl'⟩ := mom_decay d
  let G := fun s => C*exp (-a*|s|) + K*weight s
  let H := fun s => D*exp (-b*|s|) + L*weight s
  have hg : Integrable G := ((exp_abs_int ha).const_mul C).add (CylSize.env_int.const_mul K)
  have hh : Integrable H := ((exp_abs_int hb').const_mul D).add (CylSize.env_int.const_mul L)
  refine ⟨G+H,hg.add hh,?_⟩
  filter_upwards [hc,hd,hk,hl'] with h hc hd hk hl f hf t s
  have h₀ := PhaseDisk.act_zero.trans_le d.range.1.le
  have he : |(gap d h f t 0).1 s| ≤ G s :=
    (abs_sub ..).trans (add_le_add (hc f hf (t,s)) (hk (h*t) 0 h₀ s))
  have ht : |(gap d h f t 0).2 s| ≤ H s :=
    (abs_sub ..).trans (add_le_add (hd f hf (t,s)) (hl (h*t) 0 h₀ s))
  exact ⟨he.trans (le_add_of_nonneg_right ((abs_nonneg _).trans ht)),
    ht.trans (le_add_of_nonneg_left ((abs_nonneg _).trans he))⟩

lemma size_square {G u : Line} (hg : Integrable G) (he : 0 ≤ e) (hu : MemLp u 2)
    (hb : ∀ s, |u s| ≤ G s) (ht : ∀ s, |u s| ≤ e) :
    ‖pack u‖^2 ≤ e * (|∫ s, G s| + 1) := by
  have hi := integral_mono hu.integrable_sq (hg.const_mul e) (fun s => by
    change u s ^ 2 ≤ e * G s
    rw [← sq_abs,sq]
    exact mul_le_mul (ht s) (hb s) (abs_nonneg _) he)
  rw [integral_const_mul] at hi
  rw [square_norm hu]
  exact hi.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (lt_add_one _).le) he)

lemma enter (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B)
    (hi : 0 ≤ I₁) (he : 0 < ε) :
    ∃ η > 0, η ≤ 1 ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f → near d h f η →
      d.approx.SectionTube g h I₁ ε f := by
  obtain ⟨G,hg,hb'⟩ := majorant d hl hb
  let e := (ε/2)^2/(|∫ s, G s|+1)
  have h₀ : 0 < e := by unfold e; positivity
  obtain ⟨η,hη,hη',ht⟩ := central d hl hb h₀
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [hb',ht,d.valid,upper_sol d] with h hb ht hh ha f hf hn t
  have hv := hf.smooth d.geo ha
  have hz := PhaseDisk.act_zero.trans_le d.range.1.le
  have hx := (CapField.regular hh hv).square t
  have hy := sheet_sq hh (CapEmbed.in_zone (h*t) hz)
  refine ⟨0,PhaseDisk.act_zero.trans_le hi,hx,hy,?_⟩
  have hu := gap_sq hh hv hz t
  have h₁ := size_square hg h₀.le hu.1 (fun s => (hb f hf t s).1) (fun s => (ht f hf hn t s).1)
  have h₂ := size_square hg h₀.le hu.2 (fun s => (hb f hf t s).2) (fun s => (ht f hf hn t s).2)
  have hv' : e*(|∫ s, G s|+1) = (ε/2)^2 := div_mul_cancel₀ _ (by positivity)
  rw [hv'] at h₁ h₂
  apply (pair_bounds hu).2.trans
  rw [toSpace,Prod.norm_def,mul_comm,← le_div_iff₀ two_pos]
  exact max_le (le_of_sq_le_sq h₁ (half_pos he).le) (le_of_sq_le_sq h₂ (half_pos he).le)

lemma alternatives (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B) (hi : 0 ≤ I₁) :
    ∃ D > 0, ∀ ε > 0, ∃ η > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u,
      d.approx.CloseSection g A I₁ B ε η h u →
        Bounded g A D h (deficit A h u) ∧ d.approx.SectionTube g h I₁ ε (deficit A h u) := by
  obtain ⟨D,hD,hd⟩ := common d hb
  refine ⟨D,hD,fun ε he => ?_⟩
  obtain ⟨η,hη,hη',he'⟩ := enter d hl hD hi he
  refine ⟨η,hη,?_⟩
  filter_upwards [hd,he'] with h hv ht u hu
  have hf := hv I₁ ε η hη' u hu
  refine ⟨hf,?_⟩
  rcases hu with h|h
  · exact h.2
  exact ht _ hf h.2

end Tangential.CapClose
