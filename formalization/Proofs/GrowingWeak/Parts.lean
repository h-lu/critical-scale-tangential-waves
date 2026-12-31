module
public import Proofs.GrowingWeak.Strips

/-! An integration by parts formula with a compact tangential factor and square-integrable normal factors. -/
@[expose] public noncomputable section
namespace Tangential.GrowingWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

structure Test (f : Field) : Prop where
  l2 : MemLp f 2
  support : ∃ T > 0, ∀ p ∉ band T, f p = 0

variable {v : Jet} {f g u : Field} {φ ψ : Line}

lemma Test.int (hf : Test f) (hu : OnStrips u) : Integrable (u*f) :=
  hu.mul_int hf.l2 hf.support

lemma Test.add (hf : Test f) (hg : Test g) : Test (f+g) := by
  obtain ⟨T,hT,ht⟩ := hf.support
  obtain ⟨S,hS,hs⟩ := hg.support
  refine ⟨hf.l2.add hg.l2,S+T,by positivity,fun p hp => ?_⟩
  change ¬ |p.2| < S + T at hp
  rw [Pi.add_apply,ht _ (fun h => hp ((show |p.2| < T from h).trans (lt_add_of_pos_left _ hS))),
    hs _ (fun h => hp ((show |p.2| < S from h).trans (lt_add_of_pos_right _ hT))),add_zero]

lemma Test.compact (hf : Continuous f) (hs : HasCompactSupport f) : Test f := by
  obtain ⟨T,hT,ht⟩ := within_band hs
  exact ⟨hf.memLp_of_hasCompactSupport hs,T,hT,
    fun _ hp => image_eq_zero_of_notMem_tsupport (fun h => hp (ht h))⟩

lemma of_tensor (hφ : MemLp φ 2) (hψ : compactLine ψ) : Test (tensor φ ψ) := by
  have hs : MemLp ψ 2 := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2
  have hh := tensor_l2 (t:=none) hφ (hs.restrict _)
  rw [L2Cell,region,Measure.restrict_univ] at hh
  obtain ⟨B,hB⟩ := hψ.2.isCompact.exists_bound_of_continuousOn continuous_id'.continuousOn
  refine ⟨hh,|B|+1,by positivity,fun p hp => mul_eq_zero_of_right _
    (image_eq_zero_of_notMem_tsupport (fun h => hp ?_))⟩
  change |p.2| < _
  simpa only [Real.norm_eq_abs] using ((hB p.2 h).trans (le_abs_self _)).trans_lt (lt_add_one _)

lemma by_parts_x (hv : localForm v) (hf : ContDiff ℝ ∞ f) (ht : Test f) (hx : Test (dx f)) :
    (∫ p, v.2.1 p * f p) = -(∫ p, v.1 p * dx f p) := by
  have hw := (weak_jet_iff.mp (weak hv)).1
  have hd := (weak_jet_iff.mp (jet_weak (hf.of_le (by simp)))).1
  have h1 := ht.int (fst hv)
  have h2 := hx.int (val hv)
  have h : IntPartial none (1,0) (v.1*f) (v.2.1*f+v.1*dx f) :=
    ⟨partial_mul hw hd (val hv).compact (fst hv).compact (localL2_cont hf.continuous)
      (localL2_cont (dx_smooth hf).continuous),trivial,trivial,
      (ht.int (val hv)).integrableOn,(h1.add h2).integrableOn⟩
  have he := h.x_zero
  rw [region,Measure.restrict_univ,integral_add' h1 h2] at he
  exact eq_neg_of_add_eq_zero_left he

lemma by_parts_y (hv : localForm v) (hf : ContDiff ℝ ∞ f) (ht : Test f) (hy : Test (dy f)) :
    (∫ p, v.2.2 p * f p) = -(∫ p, v.1 p * dy f p) := by
  have hw := (weak_jet_iff.mp (weak hv)).2
  have hd := (weak_jet_iff.mp (jet_weak (hf.of_le (by simp)))).2
  have h1 := ht.int (snd hv)
  have h2 := hy.int (val hv)
  have h : IntPartial none (0,1) (v.1*f) (v.2.2*f+v.1*dy f) :=
    ⟨partial_mul hw hd (val hv).compact (snd hv).compact (localL2_cont hf.continuous)
      (localL2_cont (dy_smooth hf).continuous),trivial,trivial,
      (ht.int (val hv)).integrableOn,(h1.add h2).integrableOn⟩
  have he := h.y_zero
  rw [region,Measure.restrict_univ,integral_add' h1 h2] at he
  exact eq_neg_of_add_eq_zero_left he

end Tangential.GrowingWeak

