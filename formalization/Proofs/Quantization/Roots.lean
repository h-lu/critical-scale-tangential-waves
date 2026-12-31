module
public import Proofs.Quantization.Decrease

/-! Quantization and detuning bounds for every positive power cutoff. -/
@[expose] public noncomputable section
namespace Tangential.Waves
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Quantized Wall
variable {g : Geometry} {c : Cells} {p : Approximation} {b : Waves} {L P h a C : ℝ}

lemma root_iff (hf : Decrease (b.p.Dh g h) L a C) (hp : h^P ∈ Icc 0 L) (n : ℕ) :
    (b.Admitted g L P h n ↔ ∃! I, b.Root g L P h n I) ∧
      ∀ I, b.Root g L P h n I → b.Admitted g L P h n ∧
        a*I ≤ b.p.d g h n ∧ b.p.d g h n ≤ C*I := by
  have hm {I} (hi : b.Root g L P h n I) : b.Admitted g L P h n := by
    refine ⟨hi.1,(hf.solve hp.1 hp.2).mpr ⟨I,hi.2,?_⟩⟩
    intro J hj
    exact hf.anti.injOn ⟨hp.1.trans hj.1.1,hj.1.2⟩ ⟨hp.1.trans hi.2.1.1,hi.2.1.2⟩
      (hj.2.trans hi.2.2.symm)
  refine ⟨⟨fun hn => ?_, fun ⟨_,hi,_⟩ => hm hi⟩,fun I hi => ⟨hm hi,?_⟩⟩
  · obtain ⟨I,hi,hu⟩ := (hf.solve hp.1 hp.2).mp hn.2
    exact ⟨I,⟨hn.1,hi⟩,fun J hj => hu J hj.2⟩
  · rw [Approximation.d,← hi.2.2]
    exact hf.drop ⟨hp.1.trans hi.2.1.1,hi.2.1.2⟩

lemma _root_.Tangential.Approximation.FrequencyControl.decrease
    (hf : p.FrequencyControl g c L) (hg : g.Admissible) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ ρ ∈ Icc (0:ℝ) 1, Decrease (p.Dpath g h ρ) L a C := by
  obtain ⟨a,C,ha,hC,hs⟩ := hf.2
  have hl := hg.length
  refine ⟨a*g.ell,C*g.ell,mul_pos ha hl,mul_pos hC hl,?_⟩
  filter_upwards [small_iff.mp hs] with h hh ρ hρ
  refine ⟨mul_pos ha hl,fun I hi => ?_⟩
  simpa only [neg_mul] using (hh ρ hρ I hi).1

theorem quantization (hf : b.p.FrequencyControl g c L) (hg : g.Admissible)
    (hl : 0 < L) (hp : 0 < P) : b.Quantization g L P := by
  obtain ⟨a,C,ha,hC,hs⟩ := hf.decrease hg
  refine ⟨a,C,ha,hC,small_iff.mpr ?_⟩
  filter_upwards [hs,self_mem_nhdsWithin,(tendsto_power hp).eventually (gt_mem_nhds hl)]
    with h hf hh ht
  have hd : Decrease (b.p.Dh g h) L a C := hf 1 (right_mem_Icc.mpr zero_le_one)
  have hu : h^P ∈ Icc 0 L := ⟨(rpow_pos_of_pos (mem_Ioi.mp hh) _).le,le_of_lt ht⟩
  exact ⟨hu.2,fun I hi => (hd.bound I hi).2,root_iff hd hu⟩

end Tangential.Waves
