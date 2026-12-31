module
public import Proofs.TrialWeak.Scaling

/-! Restricting an unrestricted weak test to the finite rectangle. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect
variable {v : Jet} {φ : Field}

def rescale (v : Jet) : Jet := (scaled v.1,(9:ℝ) • scaled v.2.1,π • scaled v.2.2)
lemma window_test (hφ : testOn box φ) : testOn window (φ ∘ σ.symm) := by
  have hc : ContDiff ℝ ∞ (⇑σ.symm) := by
    change ContDiff ℝ ∞ (fun p : Pt => (p.1/9,p.2/π))
    fun_prop
  have hs := tsupport_comp_subset_preimage φ σ.symm.continuous
  refine ⟨hφ.1.comp hc, (σ.symm.isCompact_preimage.mpr hφ.2.1).of_isClosed_subset
    (isClosed_tsupport _) hs,?_⟩
  intro p hp
  have hh := hφ.2.2 (hs hp)
  rw [← preimage,mem_preimage,Homeomorph.apply_symm_apply] at hh
  exact hh

lemma scaled_test (φ : Field) : scaled (φ ∘ σ.symm) = φ := by
  ext p
  simp [scaled]

lemma scaled_dx (hφ : testOn box φ) : dx φ = (9:ℝ) • scaled (dx (φ ∘ σ.symm)) := by
  have hh := dx_pull ((window_test hφ).1.differentiable (by simp)) 1
  rwa [← scaled_pull,scaled_test,← scaled_pull] at hh
lemma scaled_dy (φ : Field) : dy φ = π • scaled (dy (φ ∘ σ.symm)) := by
  have hh := dy_pull 1 (φ ∘ σ.symm)
  rwa [← scaled_pull,scaled_test,← scaled_pull,div_one] at hh

lemma rescale_form (hv : StripTest Trials.strip v) : Form (rescale v) := by
  have hw := (Wall.weak_iff strip_open).mp hv.1
  have h : WeakJet window v := (Wall.weak_iff window_open).mpr
    ⟨hw.1.mono subset_strip,hw.2.mono subset_strip⟩
  refine ⟨⟨scaled_L hv.2.1.1,(scaled_L hv.2.1.2.1).const_smul 9,
    (scaled_L hv.2.1.2.2).const_smul π⟩,fun φ hφ => ?_⟩
  obtain ⟨hx,hy⟩ := h.2.2.2 _ (window_test hφ)
  change M φ ((9:ℝ) • scaled v.2.1) = -M (dx φ) (scaled v.1) ∧
    M φ (π • scaled v.2.2) = -M (dy φ) (scaled v.1)
  constructor
  · rw [scaled_dx hφ,M_sym φ,M_smul,M_smul,M_sym (scaled (dx _)),
      ← scaled_test φ,M_scaled,M_scaled,hx,scaled_test]
    ring
  rw [scaled_dy φ,M_sym φ,M_smul,M_smul,M_sym (scaled (dy _)),
    ← scaled_test φ,M_scaled,M_scaled,hy,scaled_test]
  ring

end Tangential.TrialWeak
