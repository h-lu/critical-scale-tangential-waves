module
public import Proofs.ModeTurns.Criterion

/-! Uniform marking along the indexed path and between zero and the scalar endpoint. -/
@[expose] public noncomputable section
namespace Tangential.ScalarRow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a k η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {A : ℝ → Field} {B : ℝ} {H : Steps} {U R₀ : Solutions} {i : ℕ → ℕ}


lemma varying {P Q : ℕ → ℝ → Prop}
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ e, P n e → |e| < ε)
    (hq : ∀ E : Steps, Tendsto E atTop (𝓝 0) → ∀ᶠ n in atTop, Q n (E n)) :
    ∀ᶠ n in atTop, ∀ e, P n e → Q n e := by
  classical
  have h (n : ℕ) : ∃ e : ℝ, (P n e ∨ e = 0) ∧ (Q n e → ∀ x, P n x → Q n x) := by
    by_cases hh : ∀ x, P n x → Q n x
    · exact ⟨0,Or.inr rfl,fun _ => hh⟩
    push Not at hh
    obtain ⟨x,hx,hn⟩ := hh
    exact ⟨x,Or.inl hx,fun h => (hn h).elim⟩
  choose E hE he using h
  have ht : Tendsto E atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hp ε hε] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (hE n).elim (hn _) (fun hh => by rwa [hh,abs_zero])
  exact (hq E ht).mono fun n hn => he n hn

structure Ready (g : Geometry) (c : Cells) (ξ : Line) (h : ℝ) (u R : Field) (n : ℕ) : Prop where
  solution : g.Solution h u
  cutoff : GaussianCutoff ξ
  nonneg : AntiNonneg g h u R
  marking : ∀ η ∈ ModeTurns.interval, Marking g c ξ h u R η (path g h u R n η)
  lower : ∀ e, 0 ≤ e → e ≤ path g h u R n 0 → Marking g c ξ h u R 0 e

theorem ready (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A) (hB : 0 < B)
    (hs : g.SequenceBound A B H U) (hr : g.Sections c A H U R₀)
    (hξ : GaussianCutoff ξ)
    (ht : Tendsto (fun n => g.eigenvalue (H n) (U n) (i n+1)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Ready g c ξ (H n) (U n) (R₀ n) (i n) := by
  let L := fun n => path g (H n) (U n) (R₀ n) (i n)
  have hv : Tendsto (fun n => L n 1) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [LevelEnergy.families hg hs hr] with n hn
    exact (hn.some.endpoint (i n)).symm
  have hl := PowerMatch.varying hc hg hu hB hs hr (fun n => i n+1) (by intro; omega) hv
  have hm := varying (P:=fun n e => ∃ t ∈ ModeTurns.interval, |e| ≤ |L n t|)
    (Q:=fun n e => ∀ η ∈ ModeTurns.interval, Marking g c ξ (H n) (U n) (R₀ n) η e)
    (fun ε hε => (hl ε hε).mono fun n hn e ⟨t,h₁,h₂⟩ => h₂.trans_lt (hn t h₁))
    (fun _ h => ModeGaussian.marked hc hg hu hB hs hr hξ h)
  filter_upwards [hm,hs.2,LevelEnergy.anti_nonneg hc hg hu hB hs hr] with n hn hsol ha
  have h0 : (0:ℝ) ∈ ModeTurns.interval := ⟨le_rfl,zero_le_one⟩
  refine ⟨hsol.1,hξ,ha,fun η hη => hn _ ⟨η,hη,le_rfl⟩ η hη,
    fun e he h => hn _ ⟨0,h0,?_⟩ 0 h0⟩
  rw [abs_of_nonneg he]
  exact h.trans (le_abs_self _)

end Tangential.ScalarRow
