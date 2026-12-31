module
public import Proofs.SectionJets.Product

/-! Uniform inverse lengths at marked sections whose norm stays above a positive number. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

variable {ι : Type*} {l : Filter ι} {N : ι → Line} {δ : ℝ}

lemma inverse (hd : ∀ i, ContDiff ℝ ∞ (N i)) (hδ : 0 < δ)
    (hl : ∀ᶠ i in l, δ ≤ √(N i 0)) (hb : ∀ n, Jets l n 1 N) (n : ℕ) :
    Jets l n 1 (fun i => invLength (N i)) := by
  have hN := hl.mono fun i hi => Real.sqrt_pos.mp (hδ.trans_le hi)
  have hi : Regular l (fun i => invLength (N i)) :=
    hN.mono fun i ht => invLength_smooth (hd i) ht
  have hd' (i) : ContDiff ℝ ∞ (deriv (N i)) := ContDiff.deriv' (by simpa using hd i)
  have hr : Regular l (fun i => deriv (N i)) := Eventually.of_forall fun i => (hd' i).contDiffAt
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    refine ⟨δ⁻¹,by positivity,?_⟩
    filter_upwards [hl] with i he
    simp only [iteratedDeriv_zero,invLength,abs_of_pos (inv_pos.mpr (hδ.trans_le he)),
      Pi.one_apply,mul_one]
    exact one_div_le_one_div_of_le hδ he |>.trans_eq (by rw [one_div]) |>.trans' (by rw [one_div])
  | succ n ih =>
    intro k hk
    by_cases h : k ≤ n
    · exact ih k h
    obtain rfl : k = n+1 := by omega
    have hj : Jets l n 1 (fun i => deriv (N i)) := by
      intro j hj
      simpa only [iteratedDeriv_succ'] using hb (n+1) (j+1) (by omega)
    have h2 := ih.mul ih hi hi
    have h3 := h2.mul ih (hi.mul hi) hi
    have h4 := h3.mul hj ((hi.mul hi).mul hi) hr
    simp only [one_mul] at h4
    obtain ⟨C,hC,hb'⟩ := h4 n le_rfl
    refine ⟨|-1/2| * C,by positivity,?_⟩
    filter_upwards [hb',hi,hN] with i ht hs hp
    let G : Line := fun t => invLength (N i) t * invLength (N i) t *
      invLength (N i) t * deriv (N i) t
    have he : deriv (invLength (N i)) =ᶠ[𝓝 0] fun t => (-1/2) * G t := by
      filter_upwards [(hd i).continuous.continuousAt.eventually (lt_mem_nhds hp)]
        with t ht using invLength_diff (hd i) ht
    have hg : ContDiffAt ℝ ∞ G 0 := ((hs.mul hs).mul hs).mul (hd' i).contDiffAt
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq,iteratedDeriv_const_mul _
      (hg.of_le (by simp)),abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

def sections (l : Filter ι) : Filter (ι × ℝ) := comap Prod.fst l

lemma sections_iff {P : ι × ℝ → Prop} :
    (∀ᶠ a in sections l, P a) ↔ ∀ᶠ i in l, ∀ s : ℝ, P (i,s) := by
  rw [sections,eventually_comap]
  exact ⟨fun h => h.mono fun i hi s => hi (i,s) rfl,fun h => h.mono fun i hi ⟨j,s⟩ he => by
    change j = i at he; subst j; exact hi s⟩

lemma lift {k : ℕ} (h : Jets l k 1 N) :
    Jets (sections l) k 1 (fun x => N x.1) := by
  intro m hm
  obtain ⟨C,hC,hb⟩ := h m hm
  exact ⟨C,hC,sections_iff.mpr (hb.mono fun i hi _ => hi)⟩

end Tangential.SectionJets

