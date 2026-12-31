module
public import Proofs.NeumannGap.Compact
public import Waves.Normal

/-! Reflection from the open ray without imposing a boundary value on its weak derivative. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

open TauCeti
abbrev ray := Ioi (0:ℝ)
def right (f : Line) := ray.indicator f
def ev (f : Line) : Line := fun s => right f s + right f (-s)
def od (g : Line) : Line := fun s => right g s - right g (-s)
variable {f g : Line} {u : LineJet} {R s : ℝ}

lemma ev_neg (f : Line) (s : ℝ) : ev f (-s) = ev f s := by simp [ev,add_comm]
lemma od_neg (f : Line) (s : ℝ) : od f (-s) = -od f s := by simp [od]
lemma ev_pos (f : Line) (hs : 0 < s) : ev f s = f s := by
  simp [ev,right,ray,hs,not_lt.mpr hs.le]
lemma od_pos (f : Line) (hs : 0 < s) : od f s = f s := by
  simp [od,right,ray,hs,not_lt.mpr hs.le]

lemma both (h : MemLp f 2 (volume.restrict ray)) : MemLp (ev f) 2 ∧ MemLp (od f) 2 := by
  have hp : MemLp (right f) 2 :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr h
  have hm := hp.comp_measurePreserving (Measure.measurePreserving_neg _)
  exact ⟨hp.add hm,hp.sub hm⟩

lemma weak_ray (h : LineDomain ray u) :
    HasWeakLineDerivOn volume ⟨ray,isOpen_Ioi⟩ u.1 u.2 1 := by
  have ha := locallyIntegrableOn_of_locallyIntegrable_restrict (h.1.locallyIntegrable (by norm_num))
  have hb := locallyIntegrableOn_of_locallyIntegrable_restrict (h.2.1.locallyIntegrable (by norm_num))
  refine (hasWeakLineDerivOn_iff ha hb).mpr fun φ hd hc hs => ?_
  change tsupport φ ⊆ ray at hs
  have hd' : tsupport (deriv φ) ⊆ ray := tsupport_deriv_subset.trans hs
  have he := h.2.2.2 φ hd hc hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f:=fun x => u.2 x * φ x) (s:=ray)
      (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun hy => hx (hs hy)))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (f:=fun x => u.1 x * deriv φ x) (s:=ray)
      (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun hy => hx (hd' hy))))] at he
  simp only [lineDeriv_one,smul_eq_mul,mul_comm (deriv φ _),mul_comm (φ _)]
  linarith only [he]

lemma primitive (h : LineDomain ray u) (R : ℝ) :
    ∃ c, u.1 =ᵐ[volume.restrict (Ioo 0 R)] fun t => c + ∫ s in (0:ℝ)..t, u.2 s := by
  have hi : IntegrableOn u.2 (Ioo 0 R) := by
    have hh := (h.2.1.locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_Icc (a:=(0:ℝ)) (b:=R))
    have he := hh.mono_set Ioo_subset_Icc_self
    unfold IntegrableOn ray at he
    rwa [Measure.restrict_restrict measurableSet_Ioo,inter_eq_self_of_subset_left Ioo_subset_Ioi_self] at he
  exact ((weak_ray h).mono (Ω':=⟨Ioo 0 R,isOpen_Ioo⟩) Ioo_subset_Ioi_self
    ).exists_ae_eq_add_intervalIntegral_left hi

end Tangential.NeumannGap

