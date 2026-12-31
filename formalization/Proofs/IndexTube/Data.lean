module
public import Proofs.IndexSum.Squeeze

/-! The actual stretched-tube coefficients at the two thresholds h and 0, with no extension of the physical equation. -/
@[expose] public noncomputable section
namespace Tangential.IndexTube
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit IndexSum WaveTube Tangential.Geometry SectionSample

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {i j m : ℕ} {C B T M R l ε e z D α β k w v : ℝ}
    {u f W : Field} {L Y Z₁ : Steps} {U : Solutions} {φ ψ : ℕ → ℕ} {X : ℕ → Pt} {H : Line}

def coeff (g : Geometry) (h : ℝ) (u : Field) : Data where
  outer := g.r₀/h
  inner := 1/√h
  mx := jac g h
  my := (jac g h)⁻¹
  lo := fun p => jac g h p * (read g h (g.potential h u) p - h)
  hi := fun p => jac g h p * read g h (g.potential h u) p

def seq (g : Geometry) (L : Steps) (U : Solutions) := fun n => coeff g (L n) (U n)

lemma outer (hh : 0 < h) : band (coeff g h u).outer = WaveTube.strip g h := by
  ext x
  simp only [band,coeff,WaveTube.strip,mem_ofPred_eq,abs_mul,abs_of_pos hh,lt_div_iff₀' hh]

lemma tile_eq (hh : 0 < h) : rect (coeff g h u).outer 0 (g.ell/h) = tile g h := by
  ext x
  rw [rect,outer hh]
  rfl

lemma smaller (hh : 0 < h) (hs : 2*√h < g.r₀) :
    (coeff g h u).inner ≤ (coeff g h u).outer := by
  change 1/√h ≤ g.r₀/h
  rw [le_div_iff₀ hh,one_div,show (√h)⁻¹*h = √h by
    conv_lhs => rhs; rw [← mul_self_sqrt hh.le]
    rw [inv_mul_cancel_left₀ (sqrt_pos.mpr hh).ne']]
  linarith [sqrt_nonneg h]

lemma jac_cont (hg : g.Admissible) : Continuous (jac g h) :=
  (TubeMeasure.factor_smooth hg h).continuous.comp (by unfold slow; fun_prop)

lemma continuous (hg : g.Admissible) (hu : g.Solution h u) (hs : 2*√h < g.r₀) :
    (coeff g h u).ContinuousCore := by
  let S := band (coeff g h u).inner
  have hp (p) (hx : p ∈ S) : p ∈ WaveTube.strip g h := by
    rw [← outer (u:=u) hu.1]
    exact lt_of_lt_of_le hx (smaller hu.1 hs)
  have ht : ContinuousOn (g.potential h u) g.closed :=
    (continuousOn_const.mul (hu.2.1.1.continuousOn.sub hg.smooth_p.continuousOn)).div_const _
  have hJ := (jac_cont (h:=h) hg).continuousOn (s:=S)
  exact ⟨hJ,hJ.inv₀ (fun p hx => (jac_pos hg (hp p hx)).ne'),
    hJ.mul (ht.comp (place_smooth hg h).continuous.continuousOn
      (fun p hx => subset_closure (inside hg (hp p hx))))⟩

lemma outer_limit (hg : g.Admissible) (hl : Tendsto L atTop (𝓝[>] 0)) :
    Tendsto (fun n => (seq g L U n).outer) atTop atTop := by
  simpa only [seq,coeff,div_eq_mul_inv] using! hl.inv_tendsto_nhdsGT_zero.const_mul_atTop hg.tubular.1

lemma inner_limit (hl : Tendsto L atTop (𝓝[>] 0)) :
    Tendsto (fun n => (seq g L U n).inner) atTop atTop := by
  have hh := tendsto_nhdsWithin_iff.mp hl
  have he : Tendsto (fun n => √(L n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hh.1.sqrt,hh.2.mono fun _ h => sqrt_pos.mpr h⟩
  simpa only [seq,coeff,one_div] using! he.inv_tendsto_nhdsGT_zero

end Tangential.IndexTube
