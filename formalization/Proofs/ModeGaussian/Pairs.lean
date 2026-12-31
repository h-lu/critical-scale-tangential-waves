module
public import Proofs.ModeGaussian.Values

/-! Algebra of the two coordinates and stability of avoiding zero on a closed segment. -/
@[expose] public noncomputable section
namespace Tangential.ModeGaussian
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeScale ModeIntegral ModeAxis ModeTrack
open Wall.Blowup Reflection

variable {g : Geometry} {c : Cells} {h a ρ y s t L B η S : ℝ} {ξ : Line}
  {P : Wall.Layer.Patch g} {H Y Z E D : Steps} {Q : ℕ → Pt} {F R₀ : Solutions}
  {f R : Field} {p : Pt}

def scale (ρ k : ℝ) (x : Pt) : Pt := (ρ*k*x.1,k*x.2)
def product (x y : Pt) : Pt := (x.1*y.1,x.1*y.2+x.2*y.1)

lemma pair_scale (hρ : 0 < ρ) (S : ℝ) (x y : Pt) :
    product (scale ρ ((√ρ)⁻¹/mass) x) (scale ρ ((√ρ)⁻¹*S) y) =
      scale ρ (S/mass) (product x y) := by
  have he := mass_pos
  have hs := sqrt_pos.mpr hρ
  have hh := sq_sqrt hρ.le
  ext <;> simp only [product,scale] <;> field_simp <;> rw [hh]

lemma unscale {k : ℝ} {x y : Pt} (he : Avoids (scale ρ k x) (scale ρ k y)) :
    Avoids x y := by
  intro t ht hz
  apply he t ht
  have hc : (1-t) • scale ρ k x + t • scale ρ k y = scale ρ k ((1-t) • x + t • y) := by
    ext <;> simp only [scale,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  rw [hc,hz]
  simp [scale]

lemma persist {X Y : ℕ → Pt} {x y : Pt} (hx : Tendsto X atTop (𝓝 x))
    (hy : Tendsto Y atTop (𝓝 y)) (he : Avoids x y) :
    ∀ᶠ n in atTop, Avoids (X n) (Y n) := by
  unfold Avoids
  by_contra! h
  obtain ⟨N,hN,hn⟩ := frequently_iff_seq_forall.mp h
  choose θ hθ hh using hn
  obtain ⟨z,hz,i,hi,ht⟩ := isCompact_Icc.tendsto_subseq hθ
  have hf := hN.comp hi.tendsto_atTop
  have hu := ((ht.const_sub 1).smul (hx.comp hf)).add (ht.smul (hy.comp hf))
  exact he z hz (tendsto_nhds_unique hu (tendsto_const_nhds.congr (fun n => (hh _).symm)))

def gaussianPair (g : Geometry) (c : Cells) (ξ : Line) (h : ℝ) (R : Field) (y : ℝ) : Pt :=
  (g.rGaussian c ξ h R y,h*deriv (g.rGaussian c ξ h R) y)

def Point (g : Geometry) (c : Cells) (ξ : Line) (h : ℝ) (R f : Field) (η y : ℝ) :=
  0 < g.rGaussian c ξ h R y ∧ g.pData h R f η y ≠ 0 ∧
    (η = 1 → Avoids (product (gaussianPair g c ξ h R y) (g.pData h R f η y))
      (g.dataPair c ξ h f y))

end Tangential.ModeGaussian
