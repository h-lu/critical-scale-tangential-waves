module
public import Proofs.Direction.Rescale

/-! The two prescribed constant-in-z directions, with all normal derivatives. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


variable {c : Cells} {V φ : Line} {a : ℝ}

lemma mode_rapid (hm : LineMode V a φ) (hv : MatchedLine V) (hV : Confines V)
    (hg : ∀ n, Higher Growth n (fun _ : Unit => liftLine V)) : SmoothRapid (liftLine φ) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => contDiff_line (hm.smooth hv),(hm.decay hV).2⟩
  | succ n ih =>
    apply Higher.next Rapid.gradient ih
    simp only [hm.lap_eq]
    have hh := Higher.sub Growth.sub
      (Higher.mul Growth.add Growth.mul (higher_const Unit 2 n) (hg n)) (higher_const Unit a n)
    exact Higher.mul Rapid.add Growth.mul_rapid hh ih

lemma mode_rescaled (hc : c.Lines) (hm : LineMode V a φ) (hv : MatchedLine V)
    (hV : Confines V) (hg : ∀ n, Higher Growth n (fun _ : Unit => liftLine V))
    (hu : (∫ s, φ s ^ 2) = 1) (hp : ∀ s, 0 < φ s) :
    ContDiff ℝ ∞ (unitLine c φ) ∧ (∀ p, 0 < unitLine c φ p) ∧
      (∀ z, proj (unitLine c φ) (unitLine c φ) z = 1) ∧ Exponential (unitLine c φ) := by
  have hr := mode_rapid hm hv hV hg
  have he : unitLine c φ = rescaled c (liftLine φ) := by
    ext x
    simp only [unitLine,rescaled,Cells.unitScale,Real.sqrt_inv,Pi.smul_apply,smul_eq_mul,dilate,
      liftLine,div_eq_mul_inv]
    rw [mul_comm _ x.1,mul_comm]
  rw [he]
  refine ⟨rescaled_smooth hr.smooth c,rescaled_pos hc (fun _ => hp _),rescaled_unit hc ?_,
    rescaled_decay hc hr.smooth ?_⟩
  · intro z
    simpa only [proj,liftLine,← sq] using hu
  · simpa only [Scaled,DecayOn,one_mul] using hr.scaled univ

lemma line_directions (hc : c.Lines) :
    Direction c 0 (unitLine c c.φplus) ∧
      Direction c (liftLine c.w₀) (unitLine c c.φ) := by
  have hw : PositiveCell c.upper (liftLine c.w₀) := hc.deficit.lift hc.1.1.continuous
  have hn : liftLine c.w₀ ≠ 0 := fun he => (hw.2.2 (0,0)).ne' (congrFun he _)
  have hl (n) : Higher Growth n (fun _ : Unit => liftLine c.lower) := by
    have he : liftLine c.lower = liftLine c.upper - liftLine c.w₀ := by
      ext
      simp [liftLine,Cells.w₀]
    rw [he]
    exact Higher.sub Growth.sub (upper Unit hc.isUpper n)
      ((hw.higher hc.isUpper n).map (fun _ h => h.growth))
  obtain ⟨df,hp,hu,hd⟩ := mode_rescaled hc hc.upper_mode.1 hc.1 hc.isUpper.confines
    (upper Unit hc.isUpper) hc.upper_mode.2.1 hc.upper_mode.2.2
  obtain ⟨df',hp',hu',hd'⟩ := mode_rescaled hc hc.lower_mode.1 hc.2.1 hc.lower_confines
    hl hc.lower_mode.2.1 hc.lower_mode.2.2
  refine ⟨⟨df,hp,hu,hd,fun _ => rfl,fun he => (hn he.symm).elim,?_⟩,
    df',hp',hu',hd',fun he => (hn he).elim,fun _ => rfl,?_⟩
  · rintro ⟨_,_,_,h⟩
    exact (h rfl).elim
  · rintro ⟨_,_,_,h⟩
    exact (h rfl).elim

end Tangential.Deformation

