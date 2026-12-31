module
public import Proofs.WaveSpatial.Leading

/-! Uniform profile estimates with the exact h times square root action gain, including all mixed derivatives. -/
@[expose] public noncomputable section
namespace Tangential.WaveSpatial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveParam WaveEquation WaveSheet WaveTubeJets Wall.Layer

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {i j k : ℕ} {C B K e R : ℝ}

lemma gain (hh : h ∈ Ioc (0:ℝ) 1) (hP : 0 < P) (hi : h^P ≤ I) (hB : 0 < B)
    {s t : ℝ} (hs : |s| ≤ B*h^(P+1)) (ht : |t| ≤ C*h*√(2*I)) :
    |s+t| ≤ ((B+C)*√2)*h*√I := by
  rw [Real.rpow_add hh.1,Real.rpow_one] at hs
  have he := mul_le_mul_of_nonneg_left (WaveResidual.radius hh hP hi) (mul_pos hB hh.1).le
  rw [Real.sqrt_mul zero_le_two] at ht he
  apply (abs_add_le ..).trans
  linarith only [hs,ht,he]

lemma sample_eq (hh : 0 < h) (y r : ℝ) (f : Field) :
    dilate f h (y/h,r/h) = f (y,r) := by simp only [dilate,mul_div_cancel₀ _ hh.ne']

theorem uniform (d : Built g c A I₀) (hP : 0 < P) :
    Estimate fun C h => ∀ n I, (waves d).Root g I₀ P h n I → ∀ δ,
      ∀ y r : ℝ, |r| < g.r₀ →
        |(waves d).correction g c h n I δ (y,r)| ≤ C*h*√I := by
  obtain ⟨B,hB,hb⟩ := correction_jets d hP 0 (P+1) (by positivity)
  obtain ⟨C,hC,hc⟩ := remainder_bound d 0 0
  refine ⟨(B+C)*√2,by positivity,Wall.small_iff.mpr ?_⟩
  filter_upwards [Wall.small_iff.mp hb,hc,d.valid] with h he ht hv n I hr δ y r hy
  have z := WaveTrial.circuit (b:=(waves d).w) (P:=P) hv hr
  let x : Pt := (y/h,r/h)
  have hx : |h*x.2| < g.r₀ := by simpa [x,mul_div_cancel₀ _ z.pos.ne']
  rw [← sample_eq z.pos y r ((waves d).correction g c h n I δ),correction_eq z δ hx]
  refine gain ⟨z.pos,hv.2.1⟩ hP hr.2.1.1 hB ?_ ?_
  · simpa only [WaveResidual.jet_zero] using!
      he I n z hr.2.1.1 δ (position g h x)
  simpa only [mixed_zero] using! ht I z.toPath δ x

lemma local_identity (z : Ready d P C h I δ n) (b : Patch g) (hC : 0 < C)
    (hx : |h*x.2| < g.r₀) (i j : ℕ) :
    h^(i+j) * |mixed ((waves d).correction g c h n I δ) i j (h*x.1,h*x.2)| =
      |mixed (residual d h I δ) i j x + mixed (remainder d h I δ) i j x| := by
  have he : dilate ((waves d).correction g c h n I δ) h =ᶠ[𝓝 x]
      z.extension b hC + remainder d h I δ := by
    filter_upwards [near z b hC hx,(isOpen_lt (by fun_prop :
      Continuous (fun x : Pt => |h*x.2|)) continuous_const).mem_nhds hx] with p hp ht
    rw [correction_eq z.path δ ht,hp,Pi.add_apply]
  rw [rescale (v:=z.extension b hC + remainder d h I δ) z.path.pos ((z.smooth b hC).add (remainder_reg z.path.toPath δ)) he,
    mixed_add (z.smooth b hC) (remainder_reg z.path.toPath δ),Pi.add_apply,
    (mixed_near (near z b hC hx) i j).eq_of_nhds]

theorem derivatives (d : Built g c A I₀) (hP : 0 < P) (hR : 0 < R) (i j : ℕ) :
    Estimate fun C h => ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ δ, (waves d).Critical g A h n I δ → ∀ y r : ℝ, |r| ≤ R*h →
        h^(i+j)*|mixed ((waves d).correction g c h n I δ) i j (y,r)| ≤ C*h*√I := by
  obtain ⟨B,hB,hb⟩ := flat d hP hR i j (P+1) (by positivity)
  obtain ⟨L,hL,hl⟩ := ready d hP
  obtain ⟨b⟩ := patch_exists d.geo
  obtain ⟨C,hC,hc⟩ := remainder_bound d i j
  refine ⟨(B+C)*√2,by positivity,Wall.small_iff.mpr ?_⟩
  filter_upwards [Wall.small_iff.mp hb,hc,hl,local_tube d.geo hR] with h he ht hz hu
    n I hr δ hd y r hy
  have z := hz n I hr δ hd
  have hh := z.path.pos
  let x : Pt := (y/h,r/h)
  have hx : |x.2| ≤ R := by
    rw [show x.2 = r/h from rfl,abs_div,abs_of_pos hh,div_le_iff₀ hh]
    exact hy
  have hl := local_identity z b hL (hu _ hx) i j
  rw [show (h*x.1,h*x.2) = (y,r) from by simp [x,mul_div_cancel₀ _ hh.ne']] at hl
  rw [hl]
  exact gain ⟨hh,z.path.valid.2.1⟩ hP z.low hB (he n I hr δ hd _ hx) (ht I z.path.toPath δ x)

theorem estimates (d : Built g c A I₀) (hP : 0 < P) :
    (waves d).WaveEstimates g c A I₀ P := by
  obtain ⟨C,hC,hc⟩ := uniform d hP
  refine ⟨⟨C,hC,Wall.small_iff.mpr ?_⟩,fun _ hR => derivatives d hP hR,layer d hP⟩
  filter_upwards [Wall.small_iff.mp hc] with h hh n I hr δ _ using hh n I hr δ

end Tangential.WaveSpatial
