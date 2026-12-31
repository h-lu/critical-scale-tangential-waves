module
public import Proofs.PowerWindow.Keep

/-! Uniform estimates over a compact set from bounds at arbitrary moving points. -/
@[expose] public noncomputable section
namespace Tangential.PowerFull
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}


lemma uniform {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
    {S : Set α} {Q : ℕ → α → Prop} (hS : IsCompact S)
    (h : ∀ x, ∀ X : ℕ → α, Tendsto X atTop (𝓝 x) → ∀ᶠ n in atTop, Q n (X n)) :
    ∀ᶠ n in atTop, ∀ x ∈ S, Q n x := by
  by_contra hn
  obtain ⟨i,hi,he⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  simp only [not_forall] at he
  choose X hX hbad using he
  obtain ⟨x,_,j,hj,hx⟩ := hS.tendsto_subseq hX
  obtain ⟨k,hk,hσ⟩ := strictMono_subseq_of_tendsto_atTop (hi.comp hj.tendsto_atTop)
  let σ := (i ∘ j) ∘ k
  let Y := (X ∘ j) ∘ k
  have hY : Tendsto Y atTop (𝓝 x) := hx.comp hk.tendsto_atTop
  let Z := Function.extend σ Y (fun _ => x)
  have hZ : Tendsto Z atTop (𝓝 x) := by
    intro U hU
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hY.eventually hU)
    refine eventually_atTop.2 ⟨σ N,fun m hm => ?_⟩
    by_cases hh : ∃ l, σ l = m
    · obtain ⟨l,rfl⟩ := hh
      rw [show Z (σ l) = Y l from hσ.injective.extend_apply _ _ _]
      exact hN _ (hσ.le_iff_le.mp hm)
    rw [show Z m = x from Function.extend_apply' _ _ _ hh]
    exact mem_of_mem_nhds hU
  obtain ⟨l,hl⟩ := (hσ.tendsto_atTop.eventually (h x Z hZ)).exists
  change Q (σ l) (Z (σ l)) at hl
  rw [show Z (σ l) = Y l from hσ.injective.extend_apply _ _ _] at hl
  exact hbad _ hl

lemma small {E : Steps} (h : Tendsto E atTop (𝓝 0)) (hT : 0 < T) :
    ∀ᶠ n in atTop, |E n| ≤ 1/T := by
  have hl := h.abs
  rw [abs_zero] at hl
  exact hl.eventually (ge_mem_nhds (by positivity))

def box (ρ T : ℝ) := span ρ T ×ˢ span ρ T

lemma compact_box (ρ T : ℝ) : IsCompact (box ρ T) := isCompact_Icc.prod isCompact_Icc

lemma box_inc (e : Focus g c) (T : ℝ) :
    ∀ᶠ n in atTop, box e.ρ T ⊆ PowerWindow.region g e.ρ (e.H n) T := by
  have h : ∀ᶠ n in atTop, ∀ p ∈ box e.ρ T,
      slot e.ρ (e.H n) (e.L n) p ∈ cover g (e.H n) :=
    uniform (compact_box _ _) fun _ _ hx => slot_mem e.center e.ρ hx
  filter_upwards [h] with n hn p hp
  exact ⟨hn p hp,hp.2⟩

end Tangential.PowerFull
