module
public import Proofs.ForcedLimit.Scene

/-! On a bounded translated window small marked data pass to zero Gaussian section data. -/
@[expose] public noncomputable section
namespace Tangential.ForcedLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}


open ModeGaussian ModeLocate

lemma scaled_small (hH : Tendsto H atTop (𝓝[>] 0)) (hz : ∀ n, Z n ≠ 0)
    (hX : ∀ n, mag (X n) ≤ H n * |Z n|) (ρ : ℝ) :
    Tendsto (fun n => scale ρ ((Z n)⁻¹/mass) (X n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (Z n)⁻¹ • X n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (hH.mono_right nhdsWithin_le_nhds)
    rw [norm_smul,norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr (hz n)),mul_comm]
    exact (norm_le_mag _).trans (hX n)
  have ht := ((h.fst_nhds.div_const mass).const_mul ρ).prodMk_nhds
    (h.snd_nhds.div_const mass)
  simp only [Prod.fst_zero,Prod.snd_zero,zero_div,mul_zero] at ht
  refine ht.congr fun n => ?_
  ext <;> simp only [scale,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

namespace Scene
variable (e : Scene g c A B H U V F R₀ ξ M b σ T Q K P y s W f)
include e

lemma subseq (hn : StrictMono N) :
    Scene g c A B (H ∘ N) (U ∘ N) (V ∘ N) (F ∘ N) (R₀ ∘ N) ξ (M ∘ N)
      b σ (T ∘ N) (Q ∘ N) K P y s W f :=
  ⟨e.toRun.subseq hn,e.point.comp hn.tendsto_atTop,e.normal.comp hn.tendsto_atTop,
    SmoothLimit.subseq e.cell hn.tendsto_atTop,e.first.regular,
    ModeWeak.follows_subseq e.first.value hn,ModeWeak.follows_subseq e.first.normal hn,
    ModeWeak.follows_subseq e.first.tangent hn⟩

lemma gaussian (ht : Tendsto D atTop (𝓝 t)) :
    Tendsto (fun n => scale (g.b c y) (inverse g H F Q n/mass)
      (g.dataPair c ξ (H n) (F n) (position (g.b c y) H (base Q) D n)))
      atTop (𝓝 (sectionData f t)) := by
  have h := ModeGaussian.edge e.focus e.planar.1 e.unit rfl e.cutoff
  have hq := h.read e.ambient.toBackground ht
  have hd := h.derivative e.ambient e.unit ht
  have hv : slope (liftLine eGauss) f t = proj (liftLine eGauss) (dy f) t := by
    simp [ModeIntegral.slope,dy_line,proj]
  rw [hv] at hd
  refine (hq.prodMk_nhds hd).congr (fun n => ?_)
  simp only [ModeGaussian.tests,observed,waves,reading (e.setup n) e.unit e.cutoff P,
    read_speed (e.setup n) e.unit e.cutoff P,scale,Geometry.dataPair,position]

lemma zero (ht : Tendsto (fun n => g.b c y * displacement H M Q n) atTop (𝓝 t)) :
    sectionData f t = 0 := by
  have hv := scaled_small (Z:=fun n => ModePeak.height g (H n) (F n) (Q n))
    e.sequence.1 (fun n => abs_pos.mp (e.peaks n).peak.positive) e.small (g.b c y)
  refine tendsto_nhds_unique (e.gaussian ht) (hv.congr fun n => ?_)
  simp only [inverse,position,atLine,displacement,inv_mul_cancel_left₀ e.unit.ne',
    mul_div_cancel₀ _ (e.step n).pos.ne',add_sub_cancel]

end Scene

end Tangential.ForcedLimit
