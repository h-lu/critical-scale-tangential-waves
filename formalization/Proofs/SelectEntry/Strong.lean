module
public import Proofs.SelectLaw.Components

/-! Strong convergence of physical normal sections from pointwise convergence and the uniform exponential tails. -/
@[expose] public noncomputable section
namespace Tangential.SelectEntry
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell SelectAverage SelectLaw

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε I₁ α : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

lemma strong {F : ℕ → Line} {v : Line} (ha : 0 < a) (_hC : 0 < C)
    (hf : ∀ᶠ n in atTop, MemLp (F n) 2)
    (hb : ∀ᶠ n in atTop, ∀ s, |F n s| ≤ C*exp (-a*|s|))
    (hv : MemLp v 2) (he : ∀ s, Tendsto (fun n => F n s) atTop (𝓝 (v s))) :
    Tendsto (fun n => CapSpace.pack (F n)) atTop (𝓝 (CapSpace.pack v)) := by
  have hu (s) : |v s| ≤ C*exp (-a*|s|) := le_of_tendsto (he s).abs (hb.mono fun _ h => h s)
  have hi : Tendsto (fun n => ∫ s, (F n s - v s)^2) atTop (𝓝 (∫ _s : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (hf.mono fun _ hn => (hn.sub hv).integrable_sq.aestronglyMeasurable) ?_
      ((exp_abs_int (add_pos ha ha)).const_mul ((2*C)^2))
      (Eventually.of_forall fun s => by simpa using ((he s).sub_const (v s)).pow 2)
    filter_upwards [hb] with n hn
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub ..).trans (add_le_add (hn s) (hu s))) 2).trans_eq
    rw [← two_mul,← mul_assoc,mul_pow,sq (exp _),← exp_add,neg_add,add_mul]
  rw [integral_zero] at hi
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh := hi.sqrt
  rw [Real.sqrt_zero] at hh
  apply hh.congr'
  filter_upwards [hf] with n hn
  rw [dist_eq_norm,← CapSpace.sub hn hv]
  change √(∫ s, ((F n-v) s)^2) = _
  rw [← CapSpace.square_norm (hn.sub hv),Real.sqrt_sq (norm_nonneg _)]

lemma damped_strong {F : ℝ → Field → Field} {v : Line}
    (hs : g.SequenceBound A B L U) (hd : Damped g A B F)
    (hf : ∀ᶠ n in atTop, MemLp (fun s => F (L n) (data A L U n) (Y n/L n,s)) 2)
    (hv : MemLp v 2) (he : ∀ s, Tendsto (sample A L U Y F 0 s) atTop (𝓝 (v s))) :
    Tendsto (fun n => CapSpace.pack (fun s => F (L n) (data A L U n) (Y n/L n,s)))
      atTop (𝓝 (CapSpace.pack v)) := by
  obtain ⟨a,C,ha,hC,hc⟩ := hd
  refine strong ha hC hf ?_ hv (fun s => ?_)
  · filter_upwards [hs.1.eventually hc,bound_data hs] with n hn hb s using hn _ hb (Y n/L n,s)
  exact (he s).congr fun n => by simp only [SelectCell.sample,atSpot,spot,add_zero]

end Tangential.SelectEntry
