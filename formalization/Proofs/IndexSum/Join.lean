module
public import Proofs.IndexSum.Uniform

/-! Concatenate intervals of length at least one until a single bounded remainder is left. -/
@[expose] public noncomputable section
namespace Tangential.IndexSum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {i j m : ℕ} {C B T M R l ε e z D α β k w v : ℝ}
    {p : Data} {F : ℕ → Data} {φ ψ : ℕ → ℕ} {X L : Steps} {K : Line}

lemma rest (hK : Continuous K) (hc : ∀ y ∈ Icc 0 l, |K y| ≤ C)
    (hh : 0 < h) (ha : 0 ≤ a) (hb : a ≤ l/h) (hm : l/h-a ≤ M)
    (hC : 0 ≤ C) (hu : p.Upper a (l/h) n) (he : 0 < ε) :
    Bracket p a (l/h) (expected K h a (l/h)) (ε*(l/h-a)+(C*M+n)) := by
  have hg (t) (ht : t ∈ Icc (h*a) (h*(l/h))) : K t ∈ Icc (-C) C := by
    rw [mul_div_cancel₀ _ hh.ne'] at ht
    exact abs_le.mp (hc _ ⟨(mul_nonneg hh.le ha).trans ht.1,ht.2⟩)
  obtain ⟨hl,hr⟩ := expected_bounds hK hh hb hg
  have h₁ := mul_le_mul_of_nonneg_left hm hC
  have h₂ := mul_nonneg he.le (sub_nonneg.mpr hb)
  refine ⟨0,n,?_,?_,Data.Lower.zero _ _ _,hu⟩
  · rw [Nat.cast_zero]
    linarith only [hr,h₁,h₂,Nat.cast_nonneg (α:=ℝ) n]
  linarith only [hl,h₁,h₂]

lemma concatenate (hK : Continuous K) (hc : ∀ y ∈ Icc 0 l, |K y| ≤ C)
    (hh : 0 < h) (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hu : ∀ a b, a ≤ b → b-a ≤ M → p.Upper a b n)
    (hs : ∀ a : ℝ, h*a ∈ Icc 0 l → Start p K h a M ε)
    (he : 0 < ε) (ha : 0 ≤ a) (hb : a ≤ l/h) (hm : l/h-a ≤ m) :
    Bracket p a (l/h) (expected K h a (l/h)) (ε*(l/h-a)+(C*M+n)) := by
  induction m generalizing a with
  | zero =>
    have h' : l/h-a ≤ M := by simp only [Nat.cast_zero] at hm; linarith
    exact rest hK hc hh ha hb h' hC (hu _ _ hb h') he
  | succ m ih =>
    rcases le_or_gt (l/h-a) M with h'|h'
    · exact rest hK hc hh ha hb h' hC (hu _ _ hb h') he
    obtain ⟨T,⟨ht,hT⟩,hstep⟩ := hs a ⟨mul_nonneg hh.le ha,(le_div_iff₀' hh).mp hb⟩
    have h₁ : a ≤ a+T := by linarith
    have h₂ : a+T ≤ l/h := by linarith
    have h₃ := hstep.add (ih (ha.trans h₁) h₂ (by push_cast at hm; linarith)) h₁ h₂
    rw [expected_add hK,show ε*T+(ε*(l/h-(a+T))+(C*M+n)) = ε*(l/h-a)+(C*M+n) by ring] at h₃
    exact h₃

lemma total (hw : Covers F L l K) (hK : Continuous K) (he : 0 < ε)
    (hl : Tendsto L atTop (𝓝[>] 0)) (hℓ : 0 < l) (hc : c.Lines)
    (hb : ∃ e D, 0 < e ∧ 0 < D ∧ ∀ᶠ k in atTop, Bound (F k) e D)
    (hx : Tendsto (fun k => (F k).outer) atTop atTop) :
    ∃ B ≥ 0, ∀ᶠ n in atTop, Bracket (F n) 0 (l/L n)
      ((∫ y in 0..l, K y)/L n) (ε*(l/L n)+B) := by
  obtain ⟨M,hM,hs⟩ := uniform hw hK he hl
  obtain ⟨e,D,h₁,h₂,hd⟩ := hb
  obtain ⟨R,_,j,hj⟩ := crude hc h₁ h₂ (zero_lt_one.trans_le hM)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=l)).exists_bound_of_continuousOn hK.continuousOn
  have hC' (y) (hy : y ∈ Icc 0 l) : |K y| ≤ C := by rw [← Real.norm_eq_abs]; exact hC _ hy
  have hC₀ := (abs_nonneg _).trans (hC' _ ⟨le_rfl,hℓ.le⟩)
  refine ⟨C*M+j,by have := zero_lt_one.trans_le hM; positivity,?_⟩
  filter_upwards [hs,hd,hx.eventually (eventually_gt_atTop R),
    (tendsto_nhdsWithin_iff.mp hl).2] with n hn hp hr hh
  change 0 < L n at hh
  have h := concatenate hK hC' hh hC₀ hM (hj _ hp hr) hn he le_rfl
    (div_pos hℓ hh).le (Nat.le_ceil _)
  rwa [expected,mul_zero,mul_div_cancel₀ _ hh.ne',sub_zero] at h

end Tangential.IndexSum
