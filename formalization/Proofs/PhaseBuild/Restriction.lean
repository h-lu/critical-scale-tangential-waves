module
public import Proofs.PhaseBuild.Smooth

/-! Restriction of Fréchet estimates to the physical endpoint of the slope path. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBuild
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseUpper PhasePath PhaseSum PhaseSeries

variable {g : Geometry} {c : Cells} {A F : ℝ → Field} {P : Line}
  {I₀ ρ y s t I a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}

lemma open_reg {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G) (m : ℕ) :
    IsOpen {z | ContDiffAt ℝ m f z} :=
  isOpen_iff_mem_nhds.mpr fun _ hz => ContDiffAt.eventually hz (by simp)

lemma restrict_le {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → ℝ} {z : G} (L : G →L[ℝ] E)
    (hf : ContDiffAt ℝ ∞ f (L z)) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (f ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ m f (L z)‖ * ‖L‖^m := by
  have ho := open_reg f m
  have hx : L z ∈ {y | ContDiffAt ℝ m f y} := hf.of_le (m:=m) (by simp)
  have hd : ContDiffOn ℝ m f {y | ContDiffAt ℝ m f y} :=
    fun _ hy => ContDiffAt.contDiffWithinAt hy
  have hp := ho.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hd ho.uniqueDiffOn hp.uniqueDiffOn hx
    (i:=m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen m hp (show z ∈ L ⁻¹' _ from hx),
    iteratedFDerivWithin_of_isOpen m ho hx] at he
  rw [he]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ m f (L z)) (fun _ => L)

lemma endpoint_le {f : Speed} {z : Pt} (hf : ContDiffAt ℝ ∞ f (1,z)) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun p : Pt => f (1,p)) z‖ ≤
      ‖iteratedFDeriv ℝ m f (1,z)‖ := by
  let L := ContinuousLinearMap.inr ℝ ℝ Pt
  let d : KPoint := (1,0)
  have he (p : Pt) : d + L p = (1,p) := by simp [d,L]
  have hd : ContDiffAt ℝ ∞ (fun x => f (d+x)) (L z) :=
    (show ContDiffAt ℝ ∞ f (d+L z) by rwa [he]).comp _ (f:=fun x => d+x) (by fun_prop)
  have hh := restrict_le L hd m
  have hn : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun p => by simp [L])
  rw [iteratedFDeriv_comp_add_left] at hh
  have hl := hh.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hn))
  simpa only [Function.comp_def,he] using hl

namespace Built
variable (d : Built g c A I₀)

lemma path_error (m : ℕ) :
    Estimate fun C t => ∀ q ∈ kRange I₀,
      ‖iteratedFDeriv ℝ m (fun z => d.K t z - g.Kpath c z) q‖ ≤ C*t := by
  simpa [d.coeff.start] using d.speed_error 0 m

lemma endpoint_error (m : ℕ) :
    Estimate fun C t => ∀ y : ℝ, ∀ I ∈ Icc 0 I₀,
      ‖iteratedFDeriv ℝ m (fun z : Pt => d.approx.freq t z.1 z.2 -
        g.K₀ c z.1 z.2) (y,I)‖ ≤ C*t := by
  obtain ⟨C,hC,hb⟩ := d.path_error m
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [self_mem_nhdsWithin,Wall.small_iff.mp hb] with t ht hh y I hj
  have hq : (1,y,I) ∈ kRange I₀ := ⟨⟨zero_le_one,le_rfl⟩,hj⟩
  have hd := (d.speed.smooth 0 ht hq).sub (speed_regular d.act d.geo d.range.2 hq)
  have ha := (endpoint_le (f:=fun z => d.K t z - g.Kpath c z)
    (z:=(y,I)) hd m).trans (hh _ hq)
  simpa only [Geometry.Kpath,Geometry.K₀,Geometry.jy,d.geo.path_one,
    Approximation.freq,Approximation.speed,approx] using ha

end Built

end Tangential.PhaseBuild
