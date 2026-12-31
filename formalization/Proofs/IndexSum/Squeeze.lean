module
public import Proofs.IndexSum.Join

/-! The scaled negative count and scaled multiplicity at zero from a common two-sided bracket. -/
@[expose] public noncomputable section
namespace Tangential.IndexSum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {i j m : ℕ} {C B T M R l ε e z D α β k w v : ℝ}
    {p : Data} {F : ℕ → Data} {φ ψ : ℕ → ℕ} {X L : Steps} {K : Line}

def Realizes (p : Data) (T : ℝ) (d r : ℕ) :=
  ∀ i j, p.Lower 0 T i → p.Upper 0 T j → i ≤ d ∧ d+r ≤ j

lemma error (hb : Bracket p 0 (l/h) (v/h) (ε*(l/h)+B))
    (hh : 0 < h) (hr : Realizes p (l/h) i j) :
    |h*i-v| ≤ ε*l+h*B ∧ |h*j| ≤ 2*(ε*l+h*B) := by
  obtain ⟨m,n,hm,hn,hl,hu⟩ := hb
  obtain ⟨hi,hj⟩ := hr _ _ hl hu
  have h₁ : v - (ε*l+h*B) ≤ h*i := by
    have h₀ := mul_le_mul_of_nonneg_left (hm.trans (Nat.cast_le.mpr hi)) hh.le
    rwa [mul_sub,mul_div_cancel₀ _ hh.ne',mul_add,mul_left_comm h ε,
      mul_div_cancel₀ _ hh.ne'] at h₀
  have h₂ : h*((i:ℝ)+j) ≤ v + (ε*l+h*B) := by
    have h₀ := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans hn) hh.le
    rwa [Nat.cast_add,mul_add h (v/h),mul_div_cancel₀ _ hh.ne',mul_add h (ε*(l/h)),
      mul_left_comm h ε,mul_div_cancel₀ _ hh.ne'] at h₀
  have hr₀ : 0 ≤ h*j := by positivity
  rw [abs_le,abs_of_nonneg hr₀]
  exact ⟨⟨by linarith only [h₁],by linarith only [h₂,hr₀]⟩,by linarith only [h₁,h₂]⟩

lemma squeeze (hw : Covers F L l K) (hK : Continuous K)
    (hl : Tendsto L atTop (𝓝[>] 0)) (hℓ : 0 < l) (hc : c.Lines)
    (hb : ∃ e D, 0 < e ∧ 0 < D ∧ ∀ᶠ k in atTop, Bound (F k) e D)
    (hx : Tendsto (fun k => (F k).outer) atTop atTop)
    {d r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, Realizes (F n) (l/L n) (d n) (r n)) :
    Tendsto (fun n => L n * d n) atTop (𝓝 (∫ y in 0..l, K y)) ∧
    Tendsto (fun n => L n * r n) atTop (𝓝 0) := by
  have he (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop,
      dist (L n * d n) (∫ y in 0..l, K y) < δ ∧ dist (L n * r n) 0 < δ := by
    let ε := (δ/4)/l
    have hε : 0 < ε := by unfold ε; positivity
    have heq : ε*l = δ/4 := div_mul_cancel₀ _ hℓ.ne'
    obtain ⟨B,_,ht⟩ := total hw hK hε hl hℓ hc hb hx
    obtain ⟨h₁,h₂⟩ := tendsto_nhdsWithin_iff.mp hl
    have hg : Tendsto (fun n => L n * B) atTop (𝓝 0) := by simpa using h₁.mul_const B
    filter_upwards [ht,h₂,hr,hg.eventually (gt_mem_nhds (show 0 < δ/4 by positivity))]
      with n hn hh hR hB
    obtain ⟨hi,hj⟩ := error hn hh hR
    rw [Real.dist_eq,Real.dist_eq,sub_zero]
    exact ⟨hi.trans_lt (by linarith only [heq,hB,hδ]),hj.trans_lt (by linarith only [heq,hB])⟩
  exact ⟨Metric.tendsto_nhds.mpr fun δ hδ => (he δ hδ).mono fun _ h => h.1,
    Metric.tendsto_nhds.mpr fun δ hδ => (he δ hδ).mono fun _ h => h.2⟩

end Tangential.IndexSum
