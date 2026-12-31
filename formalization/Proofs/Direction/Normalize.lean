module
public import Proofs.Direction.Scale

/-! A signed smooth choice of the unit section has uniform normal decay wherever its scale is controlled. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


def NormalizedNear (f R : Field) (z : ℝ) :=
  ∃ σ : ℝ, |σ| = 1 ∧ ∀ᶠ t in 𝓝 z, ∀ s,
    R (s,t) = σ * (invLength (sectionSq f) t * f (s,t))

variable {S : Set ℝ} {B : Line} {f R : Field} {δ z : ℝ}

lemma NormalizedNear.smooth (h : NormalizedNear f R z) (hf : SmoothRapid f)
    (hp : 0 < sectionSq f z) (s : ℝ) : ContDiffAt ℝ ∞ R (s,z) := by
  obtain ⟨σ,_,he⟩ := h
  have d := (invLength_smooth hf.sq_smooth hp).comp (s,z) contDiffAt_snd
  apply (contDiffAt_const (c := σ) |>.mul (d.mul hf.smooth.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto (s,z)).eventually he] with p h using h p.1

lemma NormalizedNear.horizontal (h : NormalizedNear f R z) (hf : SmoothRapid f) (s : ℝ)
    (i : ℕ) : ∃ σ : ℝ, |σ| = 1 ∧
      (fun t => dx^[i] R (s,t)) =ᶠ[𝓝 z] fun t => σ * (invLength (sectionSq f) t *
        dx^[i] f (s,t)) := by
  obtain ⟨σ,hσ,he⟩ := h
  refine ⟨σ,hσ,?_⟩
  filter_upwards [he] with t ht
  have hd : ContDiff ℝ (↑i) (fun r => f (r,t)) :=
    (contDiff_infty.mp hf.smooth i).comp (contDiff_id.prodMk contDiff_const)
  simp only [iter_x,ht]
  rw [iteratedDeriv_const_mul _ (contDiff_const.mul hd).contDiffAt,
    iteratedDeriv_const_mul _ hd.contDiffAt]

lemma Scaled.normalize (h : Scaled S B f) (hf : SmoothRapid f) (hr : ContDiff ℝ ∞ R)
    (hp : ∀ z ∈ S, 0 < B z) (hδ : 0 < δ) (hl : ∀ z ∈ S, δ * B z ≤ √(sectionSq f z))
    (hn : ∀ z ∈ S, NormalizedNear f R z) : DecayOn S R := by
  intro i j
  have dp (z) (hz : z ∈ S) :=
    invLength_smooth hf.sq_smooth (Real.sqrt_pos.mp ((mul_pos hδ (hp z hz)).trans_le (hl z hz)))
  have hi := inverse_jets hf.sq_smooth hp hδ hl (h.integrated hf) j
  have hg := (hf.ix i).line
  obtain ⟨C,hC,b⟩ := hi.mul (h.horizontal hf i j) (fun _ z hz => dp z hz)
    (fun s _ _ => (hg s).contDiffAt) j le_rfl
  refine ⟨C,hC,fun s z hz => ?_⟩
  obtain ⟨σ,hσ,he⟩ := (hn z hz).horizontal hf s i
  have df := (dp z hz).mul ((hg s).contDiffAt)
  rw [derivatives_commute hr,iter_y]
  change |iteratedDeriv j (fun t => dx^[i] R (s,t)) z| ≤ _
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_mul σ (df.of_le (by simp)),
    abs_mul,hσ,one_mul]
  exact (b s z hz).trans_eq (by dsimp only; rw [inv_mul_cancel_left₀ (hp z hz).ne'])

lemma DecayOn.union {T : Set ℝ} (h : DecayOn S R) (k : DecayOn T R) :
    DecayOn (S ∪ T) R := by
  intro i j
  obtain ⟨C,hC,b⟩ := h i j
  obtain ⟨D,hD,d⟩ := k i j
  refine ⟨C+D,add_pos hC hD,fun s z hz => ?_⟩
  rw [add_mul]
  rcases hz with hz|hz
  · exact (b s z hz).trans (le_add_of_nonneg_right (by positivity))
  · exact (d s z hz).trans (le_add_of_nonneg_left (by positivity))

lemma DecayOn.mono {T : Set ℝ} (h : DecayOn S R) (ht : T ⊆ S) : DecayOn T R := by
  intro i j
  obtain ⟨C,hC,b⟩ := h i j
  exact ⟨C,hC,fun s z hz => b s z (ht hz)⟩


def Atlas (R : Field) := ∀ z, ∃ f, SmoothRapid f ∧ 0 < sectionSq f z ∧ NormalizedNear f R z

lemma Atlas.smooth (h : Atlas R) : ContDiff ℝ ∞ R := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨s,z⟩
  obtain ⟨_,hf,hp,hn⟩ := h z
  exact hn.smooth hf hp s

lemma Atlas.decay (h : Atlas R) (hs : IsCompact S) : DecayOn S R := by
  refine hs.induction_on (fun _ _ => ⟨1,one_pos,fun _ _ hx => hx.elim⟩)
    (fun _ _ hst ht => ht.mono hst) (fun _ _ h1 h2 => h1.union h2) ?_
  intro z _
  obtain ⟨g,hg,hp,σ,hσ,hn⟩ := h z
  obtain ⟨δ,hδ,hd⟩ := exists_between (Real.sqrt_pos.mpr hp)
  let T := {t | δ < √(sectionSq g t) ∧ NormalizedNear g R t}
  have ht : T ∈ 𝓝 z := by
    filter_upwards [(hg.sq_smooth.continuous.sqrt.continuousAt.eventually (lt_mem_nhds hd)),
      hn.eventually_nhds] with t h1 h2 using ⟨h1,σ,hσ,h2⟩
  exact ⟨T,mem_nhdsWithin_of_mem_nhds ht,(hg.scaled T).normalize hg h.smooth
    (fun _ _ => one_pos) hδ (fun _ ht => by rw [mul_one]; exact ht.1.le)
    (fun _ ht => ht.2)⟩

end Tangential.Deformation

