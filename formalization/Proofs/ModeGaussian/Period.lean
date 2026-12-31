module
public import Proofs.ModeGaussian.Marked

/-! Checking the marked condition on one fundamental interval suffices for every real lift. -/
@[expose] public noncomputable section
namespace Tangential.ModeGaussian
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeScale ModeIntegral ModeAxis ModeTrack
open Wall.Blowup Reflection

variable {g : Geometry} {c : Cells} {h a ρ y s t L B η S : ℝ} {ξ : Line}
  {P : Wall.Layer.Patch g} {H Y Z E D : Steps} {Q : ℕ → Pt} {F R₀ : Solutions}
  {f R : Field} {p : Pt}

lemma gaussian_period (hg : g.Admissible) (c : Cells) (ξ : Line) (h : ℝ)
    (hr : ∀ y s, R (y+g.ell,s) = R (y,s)) : Function.Periodic (g.rGaussian c ξ h R) g.ell := by
  intro y
  simp only [Geometry.rGaussian,Geometry.b,hg.k_period y,hr]

lemma periodic (b : Setup g h R) (c : Cells) (ξ : Line) (f : Field) (η : ℝ) :
    Function.Periodic (Point g c ξ h R f η) g.ell := by
  have ha := gaussian_period b.geo c ξ h b.input.2.2.2.1
  have hv : Function.Periodic (g.G c ξ h f) g.ell :=
    gaussian_period b.geo c ξ h (fun y s => tube_period b.geo h y s f)
  have hp := TubeWeak.periodic b (TubeLap.base b) f
  have hx := TubeWeak.periodic b (TubeLap.base b).x f
  intro y
  simp only [Point,gaussianPair,Geometry.pData,Geometry.dataPair,ha y,ha.deriv y,
    hp y,hp.deriv y,hv y,hv.deriv y,hx y]

lemma fundamental (b : Setup g h R) (he : ∀ m ∈ Icc 0 g.ell, Point g c ξ h R f η m) :
    g.Marked c ξ h R f η := by
  intro y
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico b.geo.length y 0
  rw [zero_add] at hi
  have h := he _ (Ico_subset_Icc_self hi)
  rw [sub_eq_add_neg,← neg_smul,(periodic b c ξ f η).zsmul (-i)] at h
  exact h

lemma hit (h : Hit P c H E D F R₀) (hξ : GaussianCutoff ξ) :
    ∃ n, Point g c ξ (H n) (R₀ n) (F n) (E n) (D n) := by
  obtain ⟨N,_,ρ,y,Y,Z,X,η,t,f,R,e,hX,he⟩ := h
  obtain ⟨n,hn⟩ := (eventual e hX hξ).exists
  exact ⟨N n,(he n) ▸ (show Point g c ξ (H (N n)) (R₀ (N n)) (F (N n)) (E (N n))
    (atLine ρ (H (N n)) (Y n) (X n)) from hn)⟩

end Tangential.ModeGaussian
