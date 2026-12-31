module
public import Proofs.WaveShift.Gain
public import Proofs.WaveParam.Evaluation

/-! Localizing a jointly smooth physical source with smooth dependence in the mass space. -/
@[expose] public noncomputable section
namespace Tangential.WaveShift
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

variable {E G L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {Y B : ℝ → ℝ → E} {Z : ℝ → ℝ → G} {m : ℕ}
    {w r : ℝ → V} {q b l : ℝ → M} {U : ℝ → SupField}

open WaveLocal WaveOps WaveResidual WaveParam
variable {g : Geometry} {Y₀ : ℝ → Field}

def term (hg : g.Admissible) (h : Patch g.Ω c O) (hc : Cut O η)
    (Y₀ : ℝ → Field) (s : ℝ) : M :=
  pull hg.isOpen h hc (includeC (Wall.domain hg) (pack g (Y₀ s ∘ c.φ.symm)))

variable (hg : g.Admissible) (h : Patch g.Ω c O) (hc : Cut O η) (hY : Joint Y₀)
include hg h hc hY

lemma term_ae (s : ℝ) :
    ⇑(term hg h hc Y₀ s) =ᵐ[μ Flat.D] η * Y₀ s := by
  rw [term,pack_eq ((hY.at_phase s).continuous.comp c.φ.symm.continuous).continuousOn]
  have he := pull_ae hg.isOpen h hc ((Wall.domain hg).ae_restrict
    ((hY.at_phase s).continuous.comp c.φ.symm.continuous).continuousOn)
  simp only [Function.comp_def,Homeomorph.symm_apply_apply] at he
  exact he

lemma term_smooth : ContDiff ℝ ∞ (term hg h hc Y₀) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp hg.compact
  have hi : Joint (fun s => Y₀ s ∘ c.φ.symm) :=
    ContDiff.comp hY (f:=fun p : ℝ × Pt => (p.1,c.φ.symm p.2))
      (contDiff_fst.prodMk (c.back.comp contDiff_snd))
  exact (pull hg.isOpen h hc).contDiff.comp
    ((includeC (Wall.domain hg)).contDiff.comp (packed_smooth hi))

lemma term_mass (n : ℕ) : Mass n (term hg h hc Y₀) := by
  induction n generalizing η Y₀ with
  | zero => exact Mass.start (term_smooth hg h hc hY)
  | succ n ih =>
    apply ((ih hc.x hY).add (ih hc hY.first)).der (term_smooth hg h hc hY)
    intro s
    have hw := ((weak_iff opened).mp (smooth_weak opened
      (((hc.smooth.mul (hY.at_phase s)).of_le (by simp)).contDiffOn))).1
    have hr := (Lp.coeFn_add ..).trans
      ((term_ae hg h hc.x hY s).add (term_ae hg h hc hY.first s))
    have he : dx (η*Y₀ s) = dx η * Y₀ s + η * dx (Y₀ s) :=
      dx_mul (hc.smooth.differentiable (by simp)) ((hY.at_phase s).differentiable (by simp))
    exact der_of_weak ((hw.congr_ae (term_ae hg h hc hY s).symm).congr_ae_deriv
      ((EventuallyEq.of_eq he).trans hr.symm))

end Tangential.WaveShift
