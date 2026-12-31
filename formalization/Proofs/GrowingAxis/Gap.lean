module
public import Proofs.GrowingAxis.Basis

/-! The next spectral threshold and the full-line normal graph, in the coordinates of the frozen equation. -/
@[expose] public noncomputable section
namespace Tangential.GrowingAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation LineForm
open scoped RealInnerProductSpace

variable {c : Cells} {V φ : Line} {a b : ℝ}

def axis (c : Cells) (φ : Line) : Line := fun t => φ (t/√c.v₀) / √(√c.v₀)

def Separated (c : Cells) (V φ : Line) (a b : ℝ) :=
  0 < b ∧ a/c.v₀ < b ∧
  ∀ {t : ℝ} {u : Line}, LineMode (scaled c V) t u → t < b →
    t = a/c.v₀ ∧ ∃ r : ℝ, u = r • axis c φ

lemma separate (hc : c.Lines) (hs : LineSpectrum V a φ) :
    ∃ b, Separated c V φ a b := by
  obtain ⟨l,e,hi,_,ha,hp,he,_,_,h,_⟩ := hs
  have hd := hc.v₀_pos
  refine ⟨l 2/c.v₀,div_pos hp hd,?_,fun {t u} hu ht => ?_⟩
  · rw [← ha]
    exact (div_lt_div_iff_of_pos_right hd).mpr
      (hi (show 1 ∈ Ici (1:ℕ) by simp) (show 2 ∈ Ici (1:ℕ) by simp) (by decide))
  obtain ⟨i,hi',hx,r,hr⟩ := h _ _ (undo hc hu)
  have heq : i = 1 := by
    by_contra hn
    have hh := hi.monotoneOn (show 2 ∈ Ici (1:ℕ) by simp) (mem_Ici.mpr hi') (show 2 ≤ i by omega)
    have hk := (lt_div_iff₀ hd).mp ht
    linarith only [hh,hk,hx]
  subst i
  rw [he] at hr
  refine ⟨(eq_div_iff hd.ne').mpr (by linarith only [ha,hx]),r*√(√c.v₀),?_⟩
  ext s
  have hh := congrFun hr (s/√c.v₀)
  have hp' := Real.sqrt_pos.mpr hd
  simp only [stretch,mul_div_cancel₀ _ hp'.ne',Pi.smul_apply,smul_eq_mul] at hh
  simp only [axis,Pi.smul_apply,smul_eq_mul,hh]
  field_simp

lemma upper_shift (hc : c.Lines) :
    ∃ A, NeumannGap.Shift c.V A 1 := by
  let A : LineForm.Weight := ⟨fun s => √(c.V s),hc.V_even.smooth.continuous.sqrt⟩
  have h (s) : A s^2 = c.V s := Real.sq_sqrt (by linarith [hc.V_min s])
  refine ⟨A,hc.V_even.even,fun s => by rw [h,add_comm],fun s => ?_,fun _ hu => hu.pot hc⟩
  have hh : |s| / 2 ≤ √(3*s^2/4) := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    rw [div_pow,sq_abs]
    nlinarith [sq_nonneg s]
  rw [mul_pow,h]
  linarith only [hh.trans (hc.V_linear s),hc.V_min s]

lemma graph_repr {u : LineJet} {A : LineForm.Weight} {d : ℝ} (h : NeumannGap.Shift V A d)
    (hu : LineDomain univ u) :
    ∃ v : graph A, ⇑(J A v) =ᵐ[volume] u.1 ∧
      ‖J A v‖^2 = lineMass univ u ∧ ‖v‖^2 = lineQ univ V u + d * lineMass univ u := by
  have hw := Rank.weighted hu
  have hm := (memLp_two_iff_integrable_sq
    (A.continuous.aestronglyMeasurable.mul hw.mass.aestronglyMeasurable)).mpr (h.int_sq hw).1
  have hd : Weak u.1 u.2 := by
    apply (weak_iff (hw.mass.locallyIntegrable (by norm_num)) (hw.der.locallyIntegrable
      (by norm_num))).mpr
    intro φ
    have hk := hu.2.2.2 φ.1 φ.2.1 φ.2.2 (subset_univ _)
    simp only [Measure.restrict_univ,mul_comm (u.1 _),mul_comm (u.2 _)] at hk
    linarith only [hk]
  obtain ⟨v,hj,hv⟩ := NeumannGap.make hw.mass hw.der hm hd
  refine ⟨v,hj,?_,h.norm hw hj hv⟩
  rw [lineMass,Measure.restrict_univ,NeumannGap.norm_repr hj]

end Tangential.GrowingAxis

