module
public import Proofs.CapInterp.Strip

/-! Quantitative reduction of the normalized comparison to the ordinary Laplace operator. -/
@[expose] public noncomputable section
namespace Tangential.CapInterp
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CapField CapOrbit WaveTubeJets Wall

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {l η : ℝ} {V : ℕ → Line} {H : ℕ → ℝ} {b₀ : Bool}

lemma accuracy (d : Built g c A I₀) (hl : g.Localization c A) (hb : 0 < B)
    (n : ℕ) (he : 0 < e) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ I, CylPath.Path d h 1 I → ∀ δ η, h^n ≤ η → ∀ t R,
      (∀ x : Pt, |x.1-t| ≤ R+1 → |diff d h f I δ x| ≤ 2*η) →
      ∀ x : Pt, |x.1-t| ≤ R →
        |lap (diff d h f I δ) x - potential d h f I δ x*diff d h f I δ x| ≤ e*η := by
  obtain ⟨C,hC,hc⟩ := derivative_bound d hb n
  obtain ⟨D,hD,hd⟩ := deviations d
  obtain ⟨K,hK,hk⟩ := difference_error d hl hb (n+1)
  have he' : 0 < e/4 := by positivity
  filter_upwards [hc,hk,upper_sol d,power_small K he' n,scale_small (4*D*C) he']
    with h hc hk ha hs ht f hf I z δ η hη t R hr x hx
  have hv := z.valid
  have hu := reg hv (hf.smooth d.geo ha)
  have hg := hc f hf I z δ η hη t R hr x hx
  have hp := metric_pos hv x
  have hη' := (pow_pos z.pos n).trans_le hη
  have hw : |perturb (metric d h) (diff d h f I δ) x| ≤ e/4*η := by
    obtain ⟨h₀,h₁,h₂⟩ := hd h hv x
    apply (pert_est (metric_min hv x) h₀ h₁ h₂ _).trans
    rw [← scale_four]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hη'.le)
    apply le_trans _ (le_of_eq (show 4*D*scale h^2*(C*η) = _ by ring))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 4*D*scale h^2))
    ring_nf
    exact le_rfl
  have hq := (hk f hf I z δ x).trans (hs η hη)
  have ht' := difference (metric_smooth hv) hu (free_reg z δ) hp.ne' (state d h)
  have hi := (congrArg abs ht').trans_le ((abs_sub ..).trans (add_le_add hw hq))
  rw [abs_mul,abs_of_pos hp] at hi
  change |lap (diff d h f I δ) x - potential d h f I δ x * diff d h f I δ x| ≤ e*η
  apply le_of_mul_le_mul_left _ hp
  exact hi.trans (by
    linarith only [mul_le_mul_of_nonneg_right (metric_min hv x) (mul_pos he hη').le])

lemma potential_growth (d : Built g c A I₀) (hb : 0 < B) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f →
      ∀ I, CylPath.Path d h 1 I → ∀ δ x,
      a * |x.2| - D ≤ potential d h f I δ x ∧ |potential d h f I δ x| ≤ D*(1+|x.2|) := by
  obtain ⟨a,C,ha,hC,hg⟩ := growth d
  obtain ⟨K,hK,hk⟩ := uniform d hb
  obtain ⟨L,hL,hl⟩ := CapOrbit.jets d 0 0
  refine ⟨2*a,2*C+K+L,by positivity,by positivity,?_⟩
  filter_upwards [hg,hk,hl] with h he hv hw f hf I z δ x
  have h₁ := hv f hf x
  have h₂ := hw I z δ x
  rw [mixed_zero] at h₂
  rw [potential]
  constructor
  · linarith only [(he x).1,(abs_le.mp h₁).2,(abs_le.mp h₂).2]
  apply (abs_sub ..).trans
  apply le_trans (add_le_add ((abs_sub ..).trans (add_le_add le_rfl h₁)) h₂)
  rw [abs_mul,abs_of_pos two_pos]
  linarith only [(he x).2,mul_nonneg hK.le (abs_nonneg x.2),mul_nonneg hL.le (abs_nonneg x.2)]

end Tangential.CapInterp
