module
public import Proofs.ForcedPeak.Compact

/-! The forcing estimate controls the entire normal band used for integration in cell units. -/
@[expose] public noncomputable section
namespace Tangential.ForcedPeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModePeak ModeDecay TubeMeasure ModeBounds Wall

variable {g : Geometry} {h c C a L K M D S t ε m y : ℝ}
  {f V : Field} {p q : Pt} {T : Line}

variable {b : ModePeak.Bounds L}

open ModeChart
variable {x : Pt} {A : ℝ} (P : Layer.Patch g)

variable {H Y Z J : Steps} {U W F G : Solutions} {X : ℕ → Pt}
open Wall.Blowup ModeWindow ModeCompact

open ModeScale ModeIntegral
variable {ρ : ℝ}


lemma tail (hH : Tendsto H atTop (𝓝[>] 0))
    (v : ∀ n, Control g (H n) (W n) (U n) b (Y n) (Z n)) :
    Tail g H (viewed P H Y Z U) (b.a/2) := by
  intro A
  obtain ⟨M,hM,he⟩ := guard P b A
  exact ⟨M,hM,(hH.eventually he).mono fun n hn => hn (v n)⟩

lemma strip_guard (hH : Tendsto H atTop (𝓝[>] 0)) (hρ : 0 < ρ)
    (v : ∀ n, Control g (H n) (W n) (U n) b (Y n) (Z n)) (A : ℝ) :
    ∃ M > 0, ∀ᶠ n in atTop, ∀ p : Pt, ρ⁻¹*p.1 ∈ ReflectLift.band (H n) → |p.2| ≤ A →
      Guard (waves P ρ H Y Z U n) p (M*exp (-(b.a/2*ρ⁻¹)*|p.1|)) := by
  obtain ⟨M,hM,he⟩ := tail P hH v (ρ⁻¹*A)
  have ht : Tendsto (fun n => 2*√(H n)) atTop (𝓝 0) := by
    simpa using (hH.mono_right nhdsWithin_le_nhds).sqrt.const_mul 2
  refine ⟨(1+ρ⁻¹)*M,by positivity,?_⟩
  filter_upwards [he,ht.eventually (ge_mem_nhds (show 0 < g.r₀/4 by
    linarith [P.geo.tubular.1]))] with n hn hk p hp hy
  have hh := (v n).step.pos
  have hd := (v n).window_smooth P
  have hw : |H n*(contract ρ p).1| ≤ g.r₀/4 := (ReflectLift.band_bound hh hp).trans hk
  have hl : |(contract ρ p).2| ≤ ρ⁻¹*A := by
    rw [contract,abs_mul,abs_of_pos (inv_pos.mpr hρ)]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  obtain ⟨h₀,h₁,h₂⟩ := hn (contract ρ p) hw hl
  have hr : -(b.a/2*ρ⁻¹)*|p.1| = -(b.a/2)*|(contract ρ p).1| := by
    rw [contract,abs_mul,abs_of_pos (inv_pos.mpr hρ)]
    ring
  have hf := hd.differentiable (by simp)
  rw [hr,Guard,waves,wave,dx_dilate hf,dy_dilate hf,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,abs_mul,abs_mul ρ⁻¹,abs_of_pos (inv_pos.mpr hρ),mul_assoc]
  have hpos := mul_pos hM (exp_pos (-(b.a/2)*|(contract ρ p).1|))
  refine ⟨h₀.trans (le_mul_of_one_le_left hpos.le (le_add_of_nonneg_right (by positivity))),?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ρ⁻¹)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hpos.le)
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ρ⁻¹)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hpos.le)

variable (hH : Tendsto H atTop (𝓝[>] 0)) (hρ : 0 < ρ)
    (v₀ : ∀ n, Control g (H n) (W n) (U n) b (Y n) (Z n))
    (hf : First (waves P ρ H Y Z U) f)

include v₀ in
lemma smooth_waves (ρ : ℝ) (n : ℕ) : ContDiff ℝ ∞ (waves P ρ H Y Z U n) :=
  smooth_dilate ((v₀ n).window_smooth P) _

include hH hρ v₀ hf

lemma strip : StripDecay f (b.a/2*ρ⁻¹) := by
  intro A
  obtain ⟨M,hM,he⟩ := strip_guard P hH hρ v₀ A
  refine ⟨M,hM,fun p hp => ?_⟩
  have ht := (he.and (enters hH (ρ⁻¹*p.1))).mono fun n hn => hn.1 p hn.2 hp
  exact ⟨le_of_tendsto (hf.value.point p).abs (ht.mono fun _ h => h.1),
    le_of_tendsto (hf.normal.point p).abs (ht.mono fun _ h => h.2.1),
    le_of_tendsto (hf.tangent.point p).abs (ht.mono fun _ h => h.2.2)⟩

lemma ambient : Ambient ρ H (waves P ρ H Y Z U) f := by
  have hs := smooth_waves P v₀ ρ
  have ha := b.apos
  have hd : Continuous (dy f) := (contDiff_dy hf.regular (m:=0) (by simp)).continuous
  have ht (M : ℝ) (hM : 0 < M) (p : Pt) :
      M*exp (-(b.a/2*ρ⁻¹)*|p.1|) ≤ M :=
    mul_le_of_le_one_right hM.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg _)))
  refine ⟨⟨hs,?_,hf.value,hf.regular.continuous⟩,
    ⟨fun n => dy_smooth (hs n),?_,hf.tangent,hd⟩,hf.regular⟩
  · intro A
    obtain ⟨M,hM,he⟩ := strip_guard P hH hρ v₀ A
    exact ⟨M,hM,he.mono fun n hn p hp hy => (hn p hp hy).1.trans (ht M hM p)⟩
  intro A
  obtain ⟨M,hM,he⟩ := strip_guard P hH hρ v₀ A
  exact ⟨M,hM,he.mono fun n hn p hp hy => (hn p hp hy).2.2.trans (ht M hM p)⟩

end Tangential.ForcedPeak
