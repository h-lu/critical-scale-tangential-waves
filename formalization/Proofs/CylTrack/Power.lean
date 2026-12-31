module
public import Proofs.CylTrack.Continuation

/-! Uniform admissibility of the root track, with room for any fixed small-parameter conditions. -/
@[expose] public noncomputable section
namespace Tangential.CylTrack
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylNear

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {C B L D e m : ℝ} {η : ℝ → ℝ}


lemma power (hP : 0 < P) (hh' : 0 ≤ h) (hx : 0 < t) (ht : t ≤ C*h) (hh : C^2*h ≤ 1)
    (hi : h^P ≤ I) :
    t^(2*P) ≤ I := by
  have hv : t^2 ≤ h := by
    refine (pow_le_pow_left₀ hx.le ht 2).trans ?_
    rw [mul_pow,pow_two h,← mul_assoc]
    exact mul_le_of_le_one_left hh' hh
  rw [Real.rpow_mul hx.le,Real.rpow_two]
  exact (Real.rpow_le_rpow (sq_nonneg _) hv hP.le).trans hi

theorem follow (d : Built g c A I₀) (hP : 0 < P)
    {U : ℝ → Prop} (hu : ∀ᶠ t in 𝓝[>] (0:ℝ), U t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I n, Circuit d h ρ I n → h^P ≤ I →
      ∃ η : ℝ → ℝ, ContinuousOn η (Icc (0:ℝ) 1) ∧ η ρ = h ∧
        ∀ t ∈ Icc (0:ℝ) 1, Circuit d (η t) t I n ∧ (η t)^(2*P) ≤ I ∧ U (η t) := by
  obtain ⟨a,b,L,e,H,he⟩ := bounds d U hu
  have hh (C : ℝ) : Tendsto (fun h => C*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_mul C)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds H.width),
    (hh L).eventually (gt_mem_nhds H.lower),(hh (b/a)).eventually (gt_mem_nhds H.width),
    (hh ((b/a)^2)).eventually (ge_mem_nhds one_pos)] with h hv hm hk hl ρ I n z hi
  obtain ⟨η,hη,heq,ht⟩ := H.carry ⟨z.pos,hv⟩ z hm hk
  refine ⟨η,hη,heq,fun t h => ?_⟩
  obtain ⟨w,hw⟩ := ht t h
  exact ⟨w,power hP z.pos.le w.pos hw hl hi,he _ ⟨w.pos,hw.trans_lt hk⟩⟩

end Tangential.CylTrack
