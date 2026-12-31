module
public import Proofs.WindowTest.Spectrum

/-! Changes of variables preserving the Laplacian up to scale. -/
@[expose] public noncomputable section
namespace Tangential.WindowTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall TubeMeasure
open scoped RealInnerProductSpace

open Blowup
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B h a C δ y t k : ℝ}
  {H : Steps} {X : ℕ → Pt} {U : Solutions} {u f φ V W ψ : Field}


structure Frame (e : Pt → Pt) (k : ℝ) : Prop where
  rev : ∃ d : Pt ≃ₜ Pt, (d : Pt → Pt) = e ∧ ContDiff ℝ ∞ d.symm
  mass : ∃ b : ℝ, 0 < b ∧ ∀ F : Field, (∫ p, F (e p)) = b * ∫ p, F p
  smooth : ContDiff ℝ ∞ e
  laplace : ∀ F : Field, ContDiff ℝ ∞ F → ∀ p, lap (F ∘ e) p = k * lap F (e p)

lemma Frame.comp {e d : Pt → Pt} {r : ℝ} (s : Frame e k) (q : Frame d r) :
    Frame (e ∘ d) (k*r) := by
  obtain ⟨D,rfl,hD⟩ := q.rev
  obtain ⟨E,rfl,hE⟩ := s.rev
  obtain ⟨b,hb,hB⟩ := s.mass
  obtain ⟨c,hc,hC⟩ := q.mass
  refine ⟨⟨D.trans E,rfl,hD.comp hE⟩,⟨c*b,mul_pos hc hb,fun F => ?_⟩,
    s.smooth.comp q.smooth,fun F hF p => ?_⟩
  · rw [mul_assoc,← hB F]
    exact hC (F ∘ E)
  · rw [← Function.comp_assoc,q.laplace _ (hF.comp s.smooth),s.laplace _ hF,
      Function.comp_apply,mul_comm k r,mul_assoc]

lemma frame_move (x : Pt) (hh : 0 < h) : Frame (Blowup.move x h) (h^2) := by
  let e : Pt ≃ₜ Pt := (Homeomorph.smul (Units.mk0 h hh.ne')).trans (Homeomorph.addLeft x)
  refine ⟨⟨e,rfl,?_⟩,⟨|(h ^ Module.finrank ℝ Pt)⁻¹|,by positivity,fun F => ?_⟩,
    Blowup.move_smooth x h,fun F hF p => congrFun (lens_lap (hF.of_le (by simp)) x h) p⟩
  · change ContDiff ℝ ∞ (fun p : Pt => h⁻¹ • (-x + p))
    fun_prop
  have ht := Measure.integral_comp_smul volume (fun z => F (x+z)) h
  rw [integral_add_left_eq_self] at ht
  exact ht

lemma frame_turn (a : Circle) : Frame (turn a) 1 := by
  let d := Tangential.coord.toHomeomorph
  let r := (rotation a).toContinuousLinearEquiv
  let e := (d.symm.trans r.toHomeomorph).trans d
  refine ⟨⟨e,rfl,Tangential.coord.contDiff.comp (r.symm.contDiff.comp
    Tangential.coord.symm.contDiff)⟩,⟨1,one_pos,fun F => ?_⟩,turn_smooth a,fun F hF p => ?_⟩
  · have hc := Complex.volume_preserving_equiv_real_prod
    have hr := (rotation a).measurePreserving
    have ht := hc.comp (hr.comp hc.symm)
    rw [one_mul]
    exact ht.integral_comp e.measurableEmbedding F
  · rw [lap_turn a (hF.of_le (by simp)),one_mul]; rfl

lemma frame_mapPoint (hg : g.Admissible) (y t : ℝ) :
    Frame (mapPoint hg y t) (twoThirds (g.κ y))⁻¹ := by
  have h := (frame_turn (direction hg y)).comp
    (frame_move (-t/g.κ y,0) (inv_pos.mpr (third_pos (hg.pos y))))
  rw [one_mul,inv_pow,third_sq (hg.pos y)] at h
  exact h

end Tangential.WindowTest
