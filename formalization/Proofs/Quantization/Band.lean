module
public import Proofs.Quantization.Count

/-! Uniform admission and localization away from zero on fixed bands. -/
@[expose] public noncomputable section
namespace Tangential.Quantized
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall
variable {g : Geometry} {c : Cells} {p : Approximation} {b : Waves} {L P h a C : ℝ}

lemma admissions (hf : b.p.FrequencyControl g c L) (hg : g.Admissible)
    (hl : 0 < L) :
    ∃ d₀ a C : ℝ, 0 < d₀ ∧ 0 < a ∧ 0 < C ∧
    ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ < d₂ → d₂ < d₀ → ∀ P : ℝ, 0 < P →
      ∀ᶠ h in 𝓝[>] (0:ℝ),
        let N := b.windings g h d₁ d₂
        N.Finite ∧ |(N.ncard : ℝ) - (d₂-d₁)/(tau*h)| ≤ 1 ∧
        ∀ n ∈ N, b.Admitted g L P h n ∧
          ∀ I, b.Root g L P h n I → I ∈ Icc (d₁/C) (d₂/a) := by
  obtain ⟨a,C,ha,hC,hs⟩ := hf.decrease hg
  obtain ⟨m,M,hm,_,hm'⟩ := hf.2
  refine ⟨a*L,a,C,mul_pos ha hl,ha,hC,?_⟩
  intro d₁ d₂ h₁ h₂ hd P hp
  have hcut : ∀ᶠ h : ℝ in 𝓝[>] 0, C*h^P < d₁ := by
    simpa only [mul_zero] using ((tendsto_power hp).const_mul C).eventually
      (gt_mem_nhds (show C*0 < d₁ by simpa using h₁))
  filter_upwards [hs,small_iff.mp hm',self_mem_nhdsWithin,hcut,
    (tendsto_power hp).eventually (gt_mem_nhds hl)] with h hs hm' hh hcut hL
  have hh : 0 < h := hh
  have hu : h^P ∈ Icc 0 L := ⟨(rpow_pos_of_pos hh _).le,le_of_lt hL⟩
  have hanti : Decrease (b.p.Dh g h) L a C := hs 1 (right_mem_Icc.mpr zero_le_one)
  have hlow : 0 ≤ b.p.Dh g h L := by
    refine intervalIntegral.integral_nonneg hg.length.le (fun y _ => ?_)
    exact hm.le.trans (hm' 1 (right_mem_Icc.mpr zero_le_one) L (right_mem_Icc.mpr hl.le) |>.2 y).1.1
  have hv : d₂ < b.p.Dh g h 0 - b.p.Dh g h L :=
    hd.trans_le (hanti.drop (right_mem_Icc.mpr hl.le)).1
  obtain ⟨hfin,hcard⟩ := count (b:=b) (g:=g) hh h₂.le (hv.trans_le (sub_le_self _ hlow))
  refine ⟨hfin,hcard,?_⟩
  intro n hn
  obtain ⟨hn,hmin,hmax⟩ := hn
  unfold Approximation.d at hmin hmax
  refine ⟨⟨hn,?_,?_⟩,fun I hi => ?_⟩
  · linarith only [hv,hmax]
  · linarith only [hmin,(hanti.drop hu).2,hcut]
  · rw [← hi.2.2] at hmin hmax
    obtain ⟨h₃,h₄⟩ := hanti.drop (y:=I) ⟨hu.1.trans hi.2.1.1,hi.2.1.2⟩
    rw [mem_Icc,div_le_iff₀ hC,le_div_iff₀ ha,mul_comm I,mul_comm I]
    exact ⟨hmin.trans h₄,h₃.trans hmax⟩

end Tangential.Quantized
