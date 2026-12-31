module
public import Proofs.ModeGaussian.Limits

/-! Transfer of nonvanishing and orientation to the original mark, including the case of varying deformation parameters. -/
@[expose] public noncomputable section
namespace Tangential.ModeGaussian
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeScale ModeIntegral ModeAxis ModeTrack
open Wall.Blowup Reflection

variable {g : Geometry} {c : Cells} {h a ρ y s t L B η S : ℝ} {ξ : Line}
  {P : Wall.Layer.Patch g} {H Y Z E D : Steps} {Q : ℕ → Pt} {F R₀ : Solutions}
  {f R : Field} {p : Pt}

lemma positive (e : Observation P c ρ y H Y Z E F R₀ η f R)
    (hξ : GaussianCutoff ξ) (t : ℝ) : 0 < (limitPair R t).1 := by
  have h := edge e.center e.lines e.unit e.value hξ
  have hi := h.int e.axis.bg e.center.small t
  have hp (s : ℝ) : 0 < R (s,t) * liftLine eGauss (s,t) :=
    mul_pos (e.positive _) (e_pos s)
  have hs : Function.support (fun s => R (s,t)*liftLine eGauss (s,t)) = univ :=
    eq_univ_of_forall fun s => (hp s).ne'
  rw [limitPair,proj]
  dsimp only
  rw [integral_pos_iff_support_of_nonneg (fun s => (hp s).le) hi,hs]
  exact isOpen_univ.measure_pos volume univ_nonempty

lemma product_limit {X Y : ℕ → Pt} {x z : Pt} (hx : Tendsto X atTop (𝓝 x))
    (hz : Tendsto Y atTop (𝓝 z)) :
    Tendsto (fun n => product (X n) (Y n)) atTop (𝓝 (product x z)) :=
  (hx.fst_nhds.mul hz.fst_nhds).prodMk_nhds
    ((hx.fst_nhds.mul hz.snd_nhds).add (hx.snd_nhds.mul hz.fst_nhds))

variable (e : Observation P c ρ y H Y Z E F R₀ η f R)
  (ht : Tendsto D atTop (𝓝 t))
include e ht

theorem eventual (hξ : GaussianCutoff ξ) :
    ∀ᶠ n in atTop, Point g c ξ (H n) (R₀ n) (F n) (E n) (position ρ H Y D n) := by
  have ha := amplitude_limit e ht hξ
  have hp := projection e ht
  have h₁ := ha.fst_nhds.eventually (lt_mem_nhds (positive e hξ t))
  have h₂ := hp.eventually_ne (e.data t)
  have hh : ∀ᶠ n in atTop, E n = 1 →
      Avoids (product (gaussianPair g c ξ (H n) (R₀ n) (position ρ H Y D n))
        (g.pData (H n) (R₀ n) (F n) (E n) (position ρ H Y D n)))
        (g.dataPair c ξ (H n) (F n) (position ρ H Y D n)) := by
    by_cases hη : η = 1
    · have ho : Avoids (product (limitPair R t) (data R f η t)) (sectionData f t) := by
        rw [hη]
        exact e.orient hη t
      filter_upwards [persist (product_limit ha hp) (gaussian_limit e ht hξ) ho] with n hn _
      rw [pair_scale e.unit] at hn
      exact unscale hn
    filter_upwards [e.parameter.eventually_ne hη] with n hn he
    exact (hn he).elim
  filter_upwards [h₁,h₂,hh] with n h₁ h₂ h₃
  have hr := e.unit
  have hm := mass_pos
  refine ⟨pos_of_mul_pos_right h₁ (by positivity),fun h => h₂ ?_,h₃⟩
  simp only [h,scale,Prod.fst_zero,Prod.snd_zero,mul_zero,Prod.mk_zero_zero]

end Tangential.ModeGaussian
