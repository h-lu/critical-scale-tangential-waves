module
public import Proofs.TrialWeak.Window

/-! Exterior positivity and the single functional on the weak strip domain. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect
variable {v : Jet} {k w d z : ℝ} {U C : Field}
variable {s : Finset ℕ} {r : ℕ → Idx} {a : Vec}

lemma exterior_bound (hu : Growth U) (hv : StripTest Trials.strip v)
    (ho : ∀ p ∈ Trials.strip, 9 ≤ p.1 → d ≤ 2*U p) (k : ℝ) :
    d * (sqMass Trials.strip v.1 - sqMass window v.1) ≤
    q k U v - ∫ p in window, density k U v p := by
  have h₁ := int_density hu hv k
  have h₂ := hv.2.1.integrable_mass
  let T := Trials.strip \ window
  have hi : T ⊆ Trials.strip := sdiff_subset
  have hm : MeasurableSet T := strip_open.measurableSet.diff window_open.measurableSet
  rw [q,sqMass,sqMass,← setIntegral_sdiff window_open.measurableSet h₁ subset_strip,
    ← setIntegral_sdiff window_open.measurableSet h₂ subset_strip,← integral_const_mul]
  apply setIntegral_mono_on ((h₂.mono_set hi).const_mul _) (h₁.mono_set hi) hm
  intro p hp
  have hp' : 9 ≤ p.1 := le_of_not_gt fun h => hp.2 ⟨⟨hp.1.1,h⟩,hp.1.2⟩
  exact (mul_le_mul_of_nonneg_right (ho p hp.1 hp') (sq_nonneg _)).trans
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))))

structure Certified (k d : ℝ) (U : Field) (s : Finset ℕ) (r : ℕ → Idx) (a : Vec) : Prop where
  growth : Growth U
  exterior : ∀ p ∈ Trials.strip, 9 ≤ p.1 → d ≤ 2*U p
  finite : ∃ w z C, Check s r w z C a ∧ w^2 ≤ k^2 ∧
    ∀ x ∈ sqr, C x-z ≤ 2*scaled U x - d

lemma Certified.bound (h : Certified k d U s r a) (hv : StripTest Trials.strip v)
    (hz : constraint s r a (scaled v.1) = 0) :
    d*sqMass Trials.strip v.1 ≤ q k U v := by
  obtain ⟨w,z,C,hs,hk,hm⟩ := h.finite
  linarith only [exterior_bound h.growth hv h.exterior k,window_bound h.growth hv hs hz hk hm]

lemma constraint_sum {f g : Field} (hf : Wall.L sqr f) (hg : Wall.L sqr g) (s : Finset ℕ)
    (r : ℕ → Idx) (a : Vec) :
    constraint s r a (f+g) = constraint s r a f + constraint s r a g := by
  rw [constraint,constraint,constraint,lin,lin,lin,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coef]
  rw [M_sym,M_add_left hf hg (square_l2 (cont _)),M_sym f,M_sym g]
  ring

lemma functional (s : Finset ℕ) (r : ℕ → Idx) (a : Vec) :
    ∃ l : Field →ₗ[ℝ] ℝ, ∀ f, Wall.L Trials.strip f → l f = constraint s r a (scaled f) := by
  let E : Submodule ℝ Field := {
    carrier := {f | Wall.L Trials.strip f}
    zero_mem' := MemLp.zero
    add_mem' := fun hf hg => MemLp.add hf hg
    smul_mem' := fun c _ hf => MemLp.const_smul hf c }
  let L : E →ₗ[ℝ] ℝ := {
    toFun := fun f => constraint s r a (scaled f)
    map_add' := fun f g => constraint_sum (scaled_L f.property) (scaled_L g.property) _ _ _
    map_smul' := fun c f => constraint_smul _ _ _ c (scaled f) }
  obtain ⟨l,he⟩ := L.exists_extend
  exact ⟨l,fun f hf => LinearMap.congr_fun he ⟨f,hf⟩⟩

end Tangential.TrialWeak
